"""Exact radix-2**32 storage for public integer weights exceeding int64.

The source values are rounded floating-point interpolation results. Storage
is exact for those represented integers, but does not certify interpolation
accuracy. Both radix limbs retain the original int64 inverse-basis guard.
"""
import numpy as np

RADIX_BITS = 32
RADIX = 1 << RADIX_BITS
ENCODING = 'signed-radix32-two-limb-v1'


def split_rounded(values, inverse_row_bound):
    values = np.asarray(values)
    if values.dtype.kind != 'f' or not np.all(np.isfinite(values)):
        raise ValueError('Finite real floating-point coefficients required')
    rounded = np.rint(values)
    high_float = np.rint(rounded / RADIX)
    limb_limit = min(1 << np.finfo(values.dtype).nmant,
                     ((1 << 62) - 1) // inverse_row_bound)
    if np.max(abs(high_float)) >= limb_limit:
        raise OverflowError('High public-weight limb exceeds safe inverse-basis range')
    high = high_float.astype(np.int64)
    low_float = rounded - high_float * RADIX
    if np.max(abs(low_float)) > RADIX // 2 or np.any(low_float != np.rint(low_float)):
        raise ArithmeticError('Invalid signed radix remainder')
    low = low_float.astype(np.int64)
    if np.any(high.astype(values.dtype) * RADIX + low.astype(values.dtype) != rounded):
        raise ArithmeticError('Radix decomposition does not reproduce rounded values')
    audit = dict(integer_encoding=ENCODING, radix_bits=RADIX_BITS,
                 limb_integer_limit=int(limb_limit),
                 maximum_absolute_high_limb=int(np.max(abs(high))),
                 maximum_absolute_low_limb=int(np.max(abs(low))),
                 maximum_scaled_coefficient_ulp=float(np.max(np.spacing(abs(values)))),
                 maximum_rounding_change_to_computed_coefficients=float(np.max(abs(rounded-values))),
                 storage_exact_for_rounded_floating_coefficients=True,
                 correct_rounding_of_exact_interpolant_certified=False)
    return low, high, audit


def join_limbs(low, high):
    low, high = np.asarray(low), np.asarray(high)
    if low.shape != high.shape or low.dtype != np.int64 or high.dtype != np.int64:
        raise ValueError('Radix weight limbs must have matching int64 arrays')
    # Python integers are intentional: neither multiplication nor addition may
    # wrap modulo 2**64 before entering exact ring arithmetic.
    return high.astype(object) * RADIX + low.astype(object)


def array_parts(info):
    encoding = info.get('integer_encoding', 'int64')
    if encoding == 'int64':
        return ('v', 'w')
    if encoding != ENCODING or info.get('radix_bits') != RADIX_BITS:
        raise ValueError('Unknown public integer weight encoding')
    return ('v', 'w', 'v-high', 'w-high')


def validate_range_audit(info):
    if info.get('integer_encoding', 'int64') == 'int64':
        return info.get('maximum_scaled_public_coefficient', 0) < info.get('rounding_integer_limit', float('inf'))
    array_parts(info)
    return bool(info.get('storage_exact_for_rounded_floating_coefficients') and
                0 <= info['maximum_absolute_high_limb'] < info['limb_integer_limit'] and
                0 <= info['maximum_absolute_low_limb'] <= RADIX // 2 and
                np.isfinite(info['maximum_scaled_coefficient_ulp']))
