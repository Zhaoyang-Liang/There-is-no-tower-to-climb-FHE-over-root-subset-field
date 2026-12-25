package comparison
func(x *Experiment) OneChain(s *Set)(Trial,[]Precision) {
    result,trial:=x.run(true,1)
    return trial,x.diagnose(s,result)
}
