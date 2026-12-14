import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 378287910 (.node 232792560 (.node 84651840 (.leaf 0) (.leaf 155195040)) (.node 318558240 (.leaf 310390080) .empty)) (.node 575134560 (.node 465585120 (.leaf 387987600) .empty) (.node 698377680 (.leaf 620780160) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1074427200 (.node 931170240 (.node 902071170 (.leaf 804192480) .empty) (.node 1047566520 (.leaf 1029188160) .empty)) (.node 1181869920 (.node 1146055680 (.leaf 1110241440) .empty) (.node 1241560320 (.leaf 1227451680) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 756575820 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1745944200 (.node 1571349780 (.node 1523733120 (.leaf 1424142720) .empty) (.node 1629547920 (.leaf 1588466880) .empty)) (.node 2017535520 (.node 1946992320 (.leaf 1862340480) .empty) (.node 2172730560 (.leaf 2095133040) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2618916300 (.node 2444321880 (.node 2437475040 (.leaf 2327925600) .empty) (.node 2560718160 (.leaf 2483120640) .empty)) (.node 2793510720 (.node 2764411650 (.leaf 2666532960) .empty) (.node 2909907000 (.leaf 2891528640) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2250328080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1396755360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3142699560 (.node 3044210400 (.node 3008396160 (.leaf 2972581920) .empty) (.node 3103900800 (.leaf 3089792160) .empty)) (.node 3386073600 (.node 3375492120 (.leaf 3259095840) .empty) (.node 3450807360 (.leaf 3433690260) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3957473520 (.node 3724680960 (.node 3608284680 (.leaf 3602158560) .empty) (.node 3879876000 (.leaf 3809332800) .empty)) (.node 4190266080 (.node 4105614240 (.leaf 4035071040) .empty) (.node 4306662360 (.leaf 4299815520) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3491888400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 4772247480 (.node 4528873440 (.node 4481256780 (.leaf 4464139680) .empty) (.node 4655851200 (.leaf 4626752130) .empty)) (.node 4906550880 (.node 4870736640 (.leaf 4834922400) .empty) (.node 4966241280 (.leaf 4942365120) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5354228880 (.node 5248414080 (.node 5150535390 (.leaf 5121436320) .empty) (.node 5313147840 (.leaf 5296030740) .empty)) (.node 5587021440 (.node 5470625160 (.leaf 5464499040) .empty) (.node 5742216480 (.leaf 5671673280) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5005040040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4423058640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2936767680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12274516800 (.node 11978235360 (.node 11872420560 (.leaf 11756024280) (.leaf 11930618700)) (.node 12105213120 (.leaf 12077825760) .empty)) (.node 12427541280 (.node 12391727040 (.leaf 12355912800) .empty) (.node 12463355520 (.leaf 12454401960) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12978185220 (.node 12803590800 (.node 12697776000 (.leaf 12599897310) .empty) (.node 12926833920 (.leaf 12881188320) .empty)) (.node 13091158080 (.node 13036383360 (.leaf 12994057440) .empty) (.node 13123680570 (.leaf 13113980880) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12570798240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13501968480 (.node 13269175920 (.node 13191578400 (.leaf 13183410240) .empty) (.node 13417316640 (.leaf 13346773440) .empty)) (.node 13792959180 (.node 13734761040 (.leaf 13618364760) .empty) (.node 13940166240 (.leaf 13894040160) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14316742440 (.node 14218253280 (.node 14200346160 (.leaf 14136857280) .empty) (.node 14289881760 (.leaf 14254067520) .empty)) (.node 14560116480 (.node 14433138720 (.leaf 14325696000) .empty) (.node 14665931280 (.leaf 14588333760) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13967553600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13152779640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 14986021050 (.node 14856397920 (.node 14840525700 (.leaf 14821126320) .empty) (.node 14953498560 (.leaf 14898723840) .empty)) (.node 15279657120 (.node 15131516400 (.leaf 15053918880) .empty) (.node 15480705240 (.leaf 15364308960) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15999197760 (.node 15802506720 (.node 15756380640 (.leaf 15655299660) .empty) (.node 15966830880 (.leaf 15829894080) .empty)) (.node 16152222240 (.node 16116408000 (.leaf 16062686640) .empty) (.node 16188036480 (.leaf 16179082920) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 15597101520 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 16605869280 (.node 16450674240 (.node 16422456960 (.leaf 16295479200) .empty) (.node 16528271760 (.leaf 16467010560) .empty)) (.node 16718738400 (.node 16702866180 (.leaf 16683466800) .empty) (.node 16815839040 (.leaf 16761064320) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 17372144790 (.node 17141997600 (.node 16993856880 (.leaf 16916259360) .empty) (.node 17343045720 (.leaf 17226649440) .empty)) (.node 17517640140 (.node 17459442000 (.leaf 17438279040) .empty) (.node 17692234560 (.leaf 17537039520) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16848361530 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 16223850720 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14743528800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 5819814000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 18086191200 (.node 18014562720 (.node 17925027120 (.leaf 17861538240) (.leaf 17978748480)) (.node 18050376960 (.leaf 18041423400) .empty)) (.node 18329351040 (.node 18313014720 (.leaf 18157819680) .empty) (.node 18468209760 (.leaf 18390612240) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 18739801080 (.node 18623404800 (.node 18581078880 (.leaf 18565206660) .empty) (.node 18710702010 (.leaf 18678179520) .empty)) (.node 18856197360 (.node 18842503680 (.leaf 18778599840) .empty) (.node 19039980960 (.leaf 19004338080) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 18545807280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 19554575040 (.node 19321782480 (.node 19300619520 (.leaf 19234485270) .empty) (.node 19399380000 (.leaf 19379980620) .empty)) (.node 19787367600 (.node 19723878720 (.leaf 19691511840) .empty) (.node 19903763880 (.leaf 19876903200) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 20330550240 (.node 20020160160 (.node 19984345920 (.leaf 19948531680) .empty) (.node 20252952720 (.leaf 20175355200) .empty)) (.node 20485745280 (.node 20443419360 (.leaf 20427547140) .empty) (.node 20704844160 (.leaf 20602141560) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 19912717440 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 19088989920 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 21184122960 (.node 20951330400 (.node 20902321440 (.leaf 20866678560) .empty) (.node 21162960000 (.leaf 21096825750) .empty)) (.node 21416915520 (.node 21261720480 (.leaf 21242321100) .empty) (.node 21586219200 (.leaf 21553852320) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 21810872160 (.node 21739243680 (.node 21718176480 (.leaf 21649708080) .empty) (.node 21775057920 (.leaf 21766104360) .empty)) (.node 22037695680 (.node 21882500640 (.leaf 21846686400) .empty) (.node 22192890720 (.leaf 22115293200) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 21612951360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 22813670880 (.node 22464482040 (.node 22348085760 (.leaf 22305759840) .empty) (.node 22580878320 (.leaf 22567184640) .empty)) (.node 22968865920 (.node 22959166230 (.leaf 22930067160) .empty) (.node 23046463440 (.leaf 23025300480) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 23580516960 (.node 23475291840 (.node 23448559680 (.leaf 23279256000) .empty) (.node 23512048560 (.leaf 23482949490) .empty)) (.node 23673212640 (.node 23637398400 (.leaf 23628444840) .empty) (.node 23744841120 (.leaf 23709026880) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 23104661580 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 22289887620 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 20718537840 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 24326822520 (.node 24168100320 (.node 24055231200 (.leaf 23977633680) (.leaf 24152228100)) (.node 24210426240 (.leaf 24185921760) .empty)) (.node 24676011360 (.node 24593849280 (.leaf 24429525120) .empty) (.node 24831206400 (.leaf 24821506710) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 25374389040 (.node 25199794620 (.node 25141596480 (.leaf 24908803920) .empty) (.node 25345289970 (.leaf 25310900160) .empty)) (.node 25490785320 (.node 25451986560 (.leaf 25442857440) .empty) (.node 25535553120 (.leaf 25499738880) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 24887640960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 26014568580 (.node 25762376640 (.node 25684779120 (.leaf 25607181600) .empty) (.node 25917571680 (.leaf 25839974160) .empty)) (.node 26072766720 (.node 26048262240 (.leaf 26030440800) .empty) (.node 26326722240 (.leaf 26189163000) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 26887540680 (.node 26749981440 (.node 26693546880 (.leaf 26538351840) .empty) (.node 26771144400 (.leaf 26758892160) .empty)) (.node 27207630450 (.node 27062135100 (.leaf 27003936960) .empty) (.node 27305197920 (.leaf 27236729520) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 26456189760 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 25571367360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 27547119600 (.node 27433707840 (.node 27397893600 (.leaf 27353125800) .empty) (.node 27505336320 (.leaf 27469522080) .empty)) (.node 27702314640 (.node 27624717120 (.leaf 27585918360) .empty) (.node 27818710920 (.leaf 27779912160) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 28318530240 (.node 28051503480 (.node 27935107200 (.leaf 27892781280) .empty) (.node 28189062720 (.leaf 28167899760) .empty)) (.node 28621232640 (.node 28612321920 (.leaf 28400692320) .empty) (.node 28749881160 (.leaf 28633484880) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 27876909060 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 29260234080 (.node 29099070000 (.node 29069970930 (.leaf 28924475580) .empty) (.node 29215466280 (.leaf 29176667520) .empty)) (.node 29367676800 (.node 29331862560 (.leaf 29296048320) .empty) (.node 29448258840 (.leaf 29409460080) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 29797447680 (.node 29642252640 (.node 29593754190 (.leaf 29564655120) .empty) (.node 29755121760 (.leaf 29739249540) .empty)) (.node 30051403200 (.node 30030240240 (.leaf 29913843960) .empty) (.node 30263032800 (.leaf 30180870720) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 29487057600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 28866277440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 27314327040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 23900036160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 17829171360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 21 4 11037106080) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 28318530240 =
      [0, 575134560, 1232431200, 4436752320, 5751345600, 7175488320, 7668460800, 11913501600, 12242149920, 14789174400, 14953498560, 15802506720, 18486468000, 19636737120, 19636737120, 30673843200, 31659788160, 37411133760, 38890051200, 40998877920, 41820498720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 4 28318530240 = 11037106080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 21 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 21 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 21 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 21 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 21 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 21 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 21 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 21 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 21 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 21 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 21 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 21 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 21 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 21 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 21 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 21 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 21 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 21 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 21 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 21 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 21 4 20 phases = true := by
  decide +kernel

theorem exactSample_21_4 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((11037106080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 21 4 (by decide) 11037106080 28318530240 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
