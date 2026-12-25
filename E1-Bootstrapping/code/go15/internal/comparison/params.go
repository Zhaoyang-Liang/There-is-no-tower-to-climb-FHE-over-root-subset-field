// Parameter fixtures for computation, not a security classification.
// All circuits call Lattigo's CKKS bootstrap implementation.
package comparison

import (
	"fmt"
	b "github.com/tuneinsight/lattigo/v6/circuits/ckks/bootstrapping"
	"github.com/tuneinsight/lattigo/v6/ring"
	"github.com/tuneinsight/lattigo/v6/schemes/ckks"
	"math"
)

type Configuration struct {
	Name                            string
	LogN                            int
	N                               int
	LogSlots                        int
	ResidualLogQ, LogQ, LogP, LogQP float64
	OutputLevel                     int
	QBits, PBits                    []int
	LogScale                        int
	MainWeight, EphemeralWeight     int
	GaloisKeys                      int
	EstimateEVKBytes                int64
}

func Build(name string, logs int) (b.Parameters, Configuration, error) {
	var blank b.Parameters
	var d Configuration
	ref := b.N16QP1546H192H32
	switch name {
	case "std15":
		ref = b.N15QP768H192H32
		ref.SchemeParams.LogQ = []int{54, 46}
		ref.SchemeParams.LogDefaultScale = 46
		ref.SchemeParams.LogP = []int{55, 55}
		radius, degree, emScale := 32, 62, 54
		ref.BootstrappingParams.K = &radius
		ref.BootstrappingParams.Mod1Degree = &degree
		ref.BootstrappingParams.EvalModLogScale = &emScale
		ref.BootstrappingParams.CoeffsToSlotsFactorizationDepthAndLogScales = [][]int{{52}, {52}}
	case "std16":
	case "wide16":
		ref.SchemeParams.LogQ = []int{60, 47, 47, 47}
		ref.SchemeParams.LogDefaultScale = 47
		ref.SchemeParams.LogP = []int{57, 57, 57, 57, 57, 56, 56, 56, 56, 56, 56, 56}
	case "fit16":
		ref.SchemeParams.LogQ = []int{60, 34, 34, 34}
		ref.SchemeParams.LogDefaultScale = 34
		ref.SchemeParams.LogP = []int{61, 61, 61}
	case "near16":
		ref.SchemeParams.LogQ = []int{57, 36, 36, 36, 36}
		ref.SchemeParams.LogDefaultScale = 36
		ref.SchemeParams.LogP = []int{48, 48, 48}
	default:
		return blank, d, fmt.Errorf("unknown profile %q", name)
	}
	n := ref.SchemeParams.LogN
	if logs == 0 {
		logs = n - 1
	}
	if logs > n-1 || logs < 2 {
		return blank, d, fmt.Errorf("invalid logslots")
	}
	ref.SchemeParams.Xs = ring.Ternary{H: 128}
	lit := ref.BootstrappingParams
	noEphemeral := 0
	lit.EphemeralSecretWeight = &noEphemeral
	lit.LogN = &n
	lit.LogSlots = &logs
	lit.Xs = ref.SchemeParams.Xs
	lit.LogP = append([]int{}, ref.SchemeParams.LogP...)
	rp, err := ckks.NewParametersFromLiteral(ref.SchemeParams)
	if err != nil {
		return blank, d, err
	}
	bp, err := b.NewParametersFromLiteral(rp, lit)
	if err != nil {
		return blank, d, err
	}
	p := bp.BootstrappingParameters
	g := len(bp.GaloisElements(p)) + 1
	est := int64(2*(p.QCount()+p.PCount())*p.N()*8*(g+3)) * int64(math.Ceil(float64(p.QCount())/float64(p.PCount())))
	d = Configuration{name, n, p.N(), logs, rp.LogQ(), p.LogQ(), p.LogP(), p.LogQP(), rp.MaxLevel(), p.LogQi(), p.LogPi(), rp.LogDefaultScale(), p.XsHammingWeight(), bp.EphemeralSecretWeight, g, est}
	return bp, d, nil
}
