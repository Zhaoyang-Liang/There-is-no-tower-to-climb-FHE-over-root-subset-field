#!/usr/bin/env python3
"""Check the Group II results in Appendices H.3 and H.4.

Read the archived E1 results. Use an optional positional argument to
select an external E1-Bootstrapping/result directory.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import csv
import json
import math
import argparse


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def check_stages(bootstraps):
    """Appendix H.4. Each row pools squared errors before taking a square root."""
    labels = ("sine", "forward", "evalmod", "return")
    # RMS x 10^6 for input, forward, EvalMod, return, local, final.
    # The last two columns are minima. Round the lower bound down.
    published = {
        (800, 1): "10 0.21 83.32 171.58 27.32 192.79 192.79 9.899 10.558",
        (800, 2): "9 94.38 83.01 173.33 9.68 192.19 214.14 9.311 9.986",
        (850, 1): "10 0.21 86.31 198.55 27.32 218.34 218.34 9.687 10.282",
        (850, 2): "10 106.99 87.84 199.19 9.69 218.03 242.48 9.259 10.069",
    }
    assert len(bootstraps) == 40
    assert {k for k, v in bootstraps.items() if not v["guard"]["pass"]} == {(800, 2, 2)}
    print("H.4: J Boot. n Input Forward EvalMod Return Local Final p_sum p_obs")
    for (j, r), reference in published.items():
        sums = [0.0] * 7
        max_sum = max_error = 0.0
        n = 0
        for seed in range(1, 11):
            c = bootstraps[j, r, seed]
            if not c["guard"]["pass"]:
                continue
            n += 1
            assert c["coefficient_phase"]["max"] / (j+2) < 1.67e-10
            assert set(c["ladder"]) == set(labels)
            stages = [c["incoming_vs_ideal"]] + [c["ladder"][k] for k in labels]
            local, final = c["output_vs_input"], c["output_vs_ideal"]
            bound = math.fsum(d["max"] for d in stages)
            assert final["max"] <= bound + 1e-12
            max_sum, max_error = max(max_sum, bound), max(max_error, final["max"])
            for i, d in enumerate(stages + [local, final]):
                assert 0 <= d["rms"] <= d["max"]
                sums[i] += d["rms"]**2
        rms = [math.sqrt(s/n) for s in sums]
        assert rms[1] < 4e-10
        stage_sum = math.fsum(sums[1:5])
        share = sums[3] / stage_sum
        cross = 1 - stage_sum / sums[5]
        assert .79 < share < .84 and abs(cross) < .0025
        low = math.floor(-math.log2(max_sum)*1000) / 1000
        fields = [str(n)] + [f"{rms[i]*1e6:.2f}" for i in (0,2,3,4,5,6)]
        fields += [f"{low:.3f}", f"{-math.log2(max_error):.3f}"]
        assert " ".join(fields) == reference, fields
        print(j, r, *fields, f"(EvalMod share {share:.3%}, net cross term {cross:+.4%})")

    # The first-order model uses the unfiltered distribution of the messages.
    factor = 8 * F("0.3")**2 / 3
    assert factor == F("0.24")
    prediction = math.log2(1+factor)/2
    assert f"{prediction:.3f}" == "0.155"
    print(f"Predicted RMS precision loss: {prediction:.3f} bits")
    assert max(c["output_vs_ideal"]["max"] for (j,r,i), c in bootstraps.items()
               if r == 1) < .00081
    # sqrt(2)*0.3 < 0.425. Each of the two link defects is below 2^-20.
    assert .00081**2 + (1+.425+.00081)*2**-20 < 2.1e-6
    for j, loss in [(800, "0.152"), (850, "0.151")]:
        matched = [i for i in range(1, 11)
                   if all(bootstraps[j, r, i]["guard"]["pass"] for r in [1, 2])]
        first, second = [math.fsum(bootstraps[j, r, i]["output_vs_ideal"]["rms"]**2
                                   for i in matched) for r in (1, 2)]
        measured = math.log2(second / first) / 2
        assert f"{measured:.3f}" == loss
        print(f"J={j}: {len(matched)} matched pairs, RMS precision loss {measured:.6f} bits")


def check(path):
    profiles = {800: "rs74", 850: "j850"}
    with (path / "detail/rs74_pairs.csv").open(newline="") as file:
        records = list(csv.DictReader(file))
    pairs = {(int(r["seed"]), int(r["call"])): r for r in records}
    assert len(records) == len(pairs) == 20
    counts = Counter()
    failed_runs = set()
    observations = {}
    bootstraps = {}
    max_difference = max_link = 0
    schur_max = {1: 0, 2: 0}
    for seed in range(1, 11):
        paired_inputs = set()
        for j, profile in profiles.items():
            folder = path / "raw/main" / f"{profile}-{seed}"
            info = read(folder / "pairing.json")
            assert (info["h"], info["J"], info["seed"]) == (128, j, seed)
            paired_inputs.add(tuple(info[k] for k in ("vector", "cipher", "public_hash")))
            assert read(folder / "keys.json")["logQ"] > 92.1
            a = read(folder / "accuracy.json")
            assert (a["m"], a["N"], a["slots"], a["t0"]) == (74, 64824, 32412, 1)
            assert a["both_outputs_ordinary"] and a["ordinary_initial"]
            max_difference = max(max_difference, a["partner_vs_first"]["max"])
            max_link = max(max_link, a["link_vs_cross"]["max"])
            assert [x["cycle"] for x in a["cycles"]] == [1, 2]
            for cycle in a["cycles"]:
                r = cycle["cycle"]
                bootstraps[j, r, seed] = cycle
                pair = pairs[seed, r]
                guard = cycle["guard"]
                schur_max[r] = max(schur_max[r], guard["schur"])
                h = int(round(guard["max_carry"]))
                assert abs(guard["max_carry"] - h) < 1e-9
                assert float(pair[f"carry_{j}"]) == h
                assert guard["integrality_error"] < 1e-9 and guard["schur"] <= 1/8
                assert guard["pass"] == (h <= j)
                out = cycle["output_vs_ideal"]
                precision = -math.log2(out["max"])
                assert abs(precision - float(pair[f"bits_{j}"])) < 1e-8
                assert out["pass10"] == int(pair[f"pass10_{j}"])
                assert (out["pass10"] < 32412) == (out["max"] > 2**-10)
                events = {"overflow": h > j, "precision": out["max"] > 2**-10}
                for name, failed in events.items():
                    if failed:
                        counts[j, name, r] += 1
                        failed_runs.add((j, name, seed))
                if r == 2:
                    inherited = cycle["incoming_vs_ideal"]
                    local = cycle["output_vs_input"]
                    A, B, E = (x["max"] * 1024 for x in (inherited, local, out))
                    assert abs(A-B) <= E + 1e-9 and E <= A+B + 1e-9
                    observations[j,seed] = h, f"{precision:.4f}", out["pass10"]
                    if (j, seed) == (800, 10):
                        assert A < .4502 and B < .8412 and E > 1.0100
                        assert 10100**2 > 4502**2 + 8412**2
                        assert all(v["pass10"] == 32412 for v in (inherited, local))
                        bits = tuple(f"{10-math.log2(x):.4f}" for x in (A, B, E))
                        assert bits == ("11.1516", "10.2496", "9.9856")
                        print("Seed 10, second bootstrap, J=800. Inherited, local and final bits", bits)
        assert len(paired_inputs) == 1
    assert failed_runs == {(800,"overflow",2), (800,"precision",2), (800,"precision",10)}
    assert counts == Counter({(800,"overflow",2):1, (800,"precision",2):2})
    print("H.3: J Event First Second All Runs")
    for j in profiles:
        for event in ("overflow", "precision"):
            first, second = (counts[j, event, r] for r in (1, 2))
            runs = sum((j, event, seed) in failed_runs for seed in range(1, 11))
            name = "Overflow" if event == "overflow" else "Below ten bits"
            print(j, name, f"{first}/10 {second}/10 {first+second}/20 {runs}/10")
    print("H.3: Seed J Max_coefficient Worst_slot_bits Passing_slots")
    for k, expected in {(800,2):(814,"-1.2185",24), (850,2):(477,"10.0952",32412),
                        (800,10):(486,"9.9856",32411), (850,10):(593,"10.0971",32412)}.items():
        assert observations[k] == expected
        print(k[1], k[0], *observations[k])
    # Local ideal sine response at the actual input, before the slot map.
    for r, cap, slope in [(1, F("0.000064"), F("0.000403")),
                          (2, F("0.0000176"), F("0.000111"))]:
        assert 0 < F(schur_max[r]) < cap
        theta = 2*F(355,113)*cap   # 355/113 > pi
        assert theta**2/2 < F("0.000000081")
        assert theta / (1-theta**2/2) < slope
        print(f"Bootstrap {r}: max recorded Schur magnitude {schur_max[r]:.10g}, "
              f"local slope ratio < {float(slope):.6g}")
    assert max_difference < 2**-20 and max_link < 2**-20
    print("Maximum exit difference and link error", max_difference, max_link)
    check_stages(bootstraps)
    print("All 40 bootstraps in 20 paired runs checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain all checks.")
    default = Path(__file__).resolve().parents[2] / "E1-Bootstrapping" / "result"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("result", nargs="?", type=Path, default=default,
                        help="E1 result directory (default: sibling E1-Bootstrapping/result)")
    result = parser.parse_args().result.expanduser()
    if not (result / "detail/rs74_pairs.csv").is_file() or not (result / "raw/main").is_dir():
        parser.error("Expected detail/rs74_pairs.csv and raw/main under "
                     f"{result}. Pass the E1-Bootstrapping/result directory.")
    check(result)
