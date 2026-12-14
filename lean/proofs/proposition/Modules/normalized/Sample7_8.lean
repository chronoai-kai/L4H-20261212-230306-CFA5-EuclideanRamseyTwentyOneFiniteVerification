import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 87297210 (.node 77597520 (.node 58198140 (.leaf 0) .empty) (.node 84651840 (.leaf 82162080) .empty)) (.node 155195040 (.node 126977760 (.leaf 116396280) .empty) (.node 191711520 (.leaf 169303680) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 343062720 (.node 253955520 (.node 232792560 (.leaf 211629600) .empty) (.node 310390080 (.leaf 301260960) .empty)) (.node 413853440 (.node 407386980 (.leaf 387987600) .empty) (.node 436486050 (.leaf 426786360) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 206926720 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 724243520 (.node 637116480 (.node 620780160 (.leaf 517316800) .empty) (.node 698377680 (.leaf 672511840) .empty)) (.node 775975200 (.node 756575820 (.leaf 737176440) .empty) (.node 804192480 (.leaf 785674890) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 895356000 (.node 859541760 (.node 846518400 (.leaf 827706880) .empty) (.node 888844320 (.leaf 879438560) .empty)) (.node 973496160 (.node 966984480 (.leaf 931170240) .empty) (.leaf 1002798720)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 814773960 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 465585120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1105764660 (.node 1047566520 (.node 1040719680 (.leaf 1038612960) .empty) (.node 1086365280 (.leaf 1074427200) .empty)) (.node 1134863730 (.node 1125164040 (.leaf 1110241440) .empty) (.node 1150269120 (.leaf 1138096960) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 1435554120 (.node 1259818560 (.node 1241560320 (.leaf 1200719520) .empty) (.node 1396755360 (.leaf 1345023680) .empty)) (.node 1494773280 (.node 1474352880 (.leaf 1454953500) .empty) (.leaf 1513151640)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1163962800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 1681279600 (.node 1608384960 (.node 1577816240 (.leaf 1566059040) .empty) (.node 1650710880 (.leaf 1629547920) .empty)) (.node 1735362720 (.node 1707145440 (.leaf 1693036800) .empty) (.node 1775043270 (.leaf 1745944200) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2017535520 (.node 1862340480 (.node 1823541720 (.leaf 1804142340) .empty) (.node 1999277280 (.leaf 1889727840) .empty)) (.node 2108826720 (.node 2095133040 (.leaf 2058376320) .empty) (.leaf 2113040160)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 1784742960 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1551950400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1034633600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 2184668640 (.node 2148854400 (.node 2133931800 (.leaf 2124232110) .empty) (.node 2172730560 (.leaf 2153331180) .empty)) (.node 2220482880 (.node 2218376160 (.leaf 2211529320) .empty) (.node 2256297120 (.leaf 2224462240) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 2405523120 (.node 2352430080 (.node 2327925600 (.leaf 2292111360) .empty) (.node 2370251520 (.leaf 2363739840) .empty)) (.node 2444321880 (.node 2431388960 (.leaf 2412577440) .empty) (.node 2473420950 (.leaf 2454903360) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 2285599680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 2677114440 (.node 2560718160 (.node 2534852320 (.leaf 2502520020) .empty) (.node 2638315680 (.leaf 2586584000) .empty)) (.node 2793510720 (.node 2741779040 (.leaf 2690047360) .empty) (.node 2832309480 (.leaf 2822609790) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 2957834880 (.node 2871108240 (.node 2851708860 (.leaf 2848285440) .empty) (.node 2948705760 (.leaf 2916033120) .empty)) (.node 3052169120 (.node 3047466240 (.leaf 3026303280) .empty) (.leaf 3067384320)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 2845242400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 2483120640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 3174444000 (.node 3142699560 (.node 3132118080 (.leaf 3103900800) .empty) (.node 3171798630 (.leaf 3155632480) .empty)) (.node 3200897700 (.node 3181498320 (.leaf 3176933760) .empty) (.node 3216769920 (.leaf 3210086880) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 3438167040 (.node 3402352800 (.node 3388425040 (.leaf 3366538560) .empty) (.node 3433690260 (.leaf 3414290880) .empty)) (.node 3491888400 (.node 3473981280 (.leaf 3453089640) .empty) (.leaf 7009642640)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 3259095840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 7204317120 (.node 7138971840 (.node 7127033760 (.leaf 7113106000) .empty) (.node 7198662240 (.leaf 7162848000) .empty)) (.node 7245668430 (.node 7234476480 (.leaf 7216569360) .empty) (.node 7270290720 (.leaf 7255368120) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 7491687840 (.node 7341919200 (.node 7306104960 (.leaf 7294166880) .empty) (.node 7449361920 (.leaf 7377733440) .empty)) (.node 7526959440 (.node 7507560060 (.leaf 7498370880) .empty) (.leaf 7534013760)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 7274767500 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 7011164160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 3089792160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 2120998880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 7641073440 (.node 7604556960 (.node 7576339680 (.leaf 7565758200) .empty) (.node 7623956340 (.leaf 7618665600) .empty)) (.node 7682154480 (.node 7660991520 (.leaf 7656288640) .empty) (.node 7759752000 (.leaf 7750622880) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 7914947040 (.node 7863215360 (.node 7860172320 (.leaf 7856748900) .empty) (.node 7885847970 (.leaf 7876148280) .empty)) (.node 8018410400 (.node 7969721760 (.leaf 7966678720) .empty) (.node 8070142080 (.leaf 8061973920) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 7837349520 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 8235036810 (.node 8205937740 (.node 8173605440 (.leaf 8147739600) .empty) (.node 8225337120 (.leaf 8211228480) .empty)) (.node 8277068800 (.node 8264135880 (.leaf 8253554400) .empty) (.node 8302934640 (.leaf 8295880320) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 8487974880 (.node 8416346400 (.node 8380532160 (.leaf 8356027680) .empty) (.node 8483995520 (.leaf 8452160640) .empty)) (.node 8555126580 (.node 8535727200 (.leaf 8523789120) .empty) (.leaf 8559603360)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 8338206240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 8121873760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 8631231840 (.node 8595417600 (.node 8587458880 (.leaf 8584225650) .empty) (.node 8613324720 (.leaf 8599631040) .empty)) (.node 8818729920 (.node 8709180480 (.leaf 8690922240) .empty) (.node 8846117280 (.leaf 8820251440) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 8962513560 (.node 8923714800 (.node 8919630720 (.leaf 8904315420) .empty) (.node 8933414490 (.leaf 8928279360) .empty)) (.node 9015420960 (.node 9001312320 (.leaf 8973095040) .empty) (.leaf 9027178160)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 8884916040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 9213684480 (.node 9142398720 (.node 9100072800 (.leaf 9078909840) .empty) (.node 9195306120 (.leaf 9156507360) .empty)) (.node 9259970720 (.node 9253504260 (.leaf 9234104880) .empty) (.node 9282603330 (.leaf 9272903640) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 9583293720 (.node 9544494960 (.node 9466897440 (.leaf 9363434080) .empty) (.node 9570360800 (.leaf 9558188640) .empty)) (.node 9634030560 (.node 9622092480 (.leaf 9602693100) .empty) (.leaf 9660891240)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 9311702400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 9057746880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 8574525960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 9734961600 (.node 9692635680 (.node 9673824160 (.leaf 9669844800) .empty) (.node 9725555840 (.leaf 9705659040) .empty)) (.node 9813101760 (.node 9777287520 (.leaf 9741473280) .empty) (.node 9829019200 (.leaf 9819613440) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 9922782870 (.node 9884730240 (.node 9880750880 (.leaf 9861939360) .empty) (.node 9893683800 (.leaf 9886836960) .empty)) (.node 9971281320 (.node 9951881940 (.leaf 9932482560) .empty) (.node 10010080080 (.leaf 9984214240) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 9848916000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 10294604320 (.node 10242872640 (.node 10191140960 (.leaf 10087677600) .empty) (.node 10281671400 (.leaf 10271971710) .empty)) (.node 10359268920 (.node 10320470160 (.leaf 10301070780) .empty) (.node 10454502240 (.leaf 10398067680) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 10592061480 (.node 10539154080 (.node 10516746240 (.leaf 10496828160) .empty) (.node 10581480000 (.leaf 10553262720) .empty)) (.node 10626295680 (.node 10623805920 (.leaf 10621160550) .empty) (.leaf 10630860240)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 10475665200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 10071341280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 10837786960 (.node 10734323600 (.node 10708457760 (.leaf 10650259620) .empty) (.node 10824854040 (.leaf 10735845120) .empty)) (.node 10887528960 (.node 10863652800 (.leaf 10845394560) .empty) (.node 10928998080 (.leaf 10923343200) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 11018847840 (.node 10980049080 (.node 10970349390 (.leaf 10959157440) .empty) (.node 10999448460 (.leaf 10994971680) .empty)) (.node 11070579520 (.node 11066600160 (.leaf 11030785920) .empty) (.leaf 11102414400)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 10941250320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 11290439160 (.node 11251640400 (.node 11216368800 (.leaf 11174042880) .empty) (.node 11277506240 (.leaf 11258694720) .empty)) (.node 11329237920 (.node 11319538230 (.leaf 11301020640) .empty) (.node 11348637300 (.leaf 11343346560) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 11581429860 (.node 11484432960 (.node 11475303840 (.leaf 11406835440) .empty) (.node 11536164640 (.leaf 11492601120) .empty)) (.node 11600829240 (.node 11587896320 (.leaf 11584853280) .empty) (.leaf 11639628000)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 11380969600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 11138228640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 10634944320 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 9667738080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 7552825280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 7 8 3724680960) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (7 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 465585120 =
      [0, 0, 931170240, 3259095840, 3259095840, 3259095840, 3259095840, 4655851200, 4655851200, 5121436320, 7449361920, 7449361920, 7914947040, 7914947040, 7914947040, 11639628000, 11639628000, 13967553600, 13967553600, 13967553600, 14433138720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 7 8 465585120 = 3724680960 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 7 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 7 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 7 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 7 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 7 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 7 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 7 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 7 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 7 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 7 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 7 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 7 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 7 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 7 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 7 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 7 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 7 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 7 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 7 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 7 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 7 8 20 phases = true := by
  decide +kernel

theorem exactSample_7_8 :
    ramseyMaxGap ((7 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((3724680960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 7 8 (by decide) 3724680960 465585120 phases ?_ phasesBound witnessGap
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
