import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 232792560 (.node 116396280 (.leaf 89535600) (.leaf 196978320)) (.node 387987600 (.leaf 257297040) .empty)) (.node 640179540 (.node 613725840 (.leaf 543182640) .empty) (.node 698377680 (.leaf 656051760) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 960269310 (.node 862701840 (.node 814773960 (.leaf 807927120) .empty) (.node 931170240 (.leaf 917476560) .empty)) (.node 1280359080 (.node 1163962800 (.leaf 972251280) .empty) (.node 1414662480 (.leaf 1396755360) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 805820400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1825583760 (.node 1756525680 (.node 1629547920 (.leaf 1484052570) .empty) (.node 1804142340 (.leaf 1798851600) .empty)) (.node 2023504560 (.node 1978736760 (.leaf 1862340480) .empty) (.node 2250328080 (.leaf 2095133040) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5100273360 (.node 5043838800 (.node 4888643760 (.leaf 4772247480) .empty) (.node 5063238180 (.leaf 5057947440) .empty)) (.node 5354228880 (.node 5175157680 (.leaf 5142599280) .empty) (.node 5403237840 (.leaf 5383327950) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2327925600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1474352880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5975009040 (.node 5783999760 (.node 5703417720 (.leaf 5664618960) .empty) (.node 5897411520 (.leaf 5819814000) .empty)) (.node 6200747280 (.node 6130204080 (.leaf 6052606560) .empty) (.node 6243073200 (.leaf 6227200980) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6668822160 (.node 6518191680 (.node 6401795400 (.leaf 6392841840) .empty) (.node 6614047440 (.leaf 6559272720) .empty)) (.node 6906179280 (.node 6750984240 (.leaf 6723596880) .empty) (.node 6983776800 (.leaf 6971524560) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6285399120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7343547120 (.node 7216569360 (.node 7100173080 (.leaf 7071074010) .empty) (.node 7301221200 (.leaf 7274767500) .empty)) (.node 7526959440 (.node 7449361920 (.leaf 7391163780) .empty) (.node 7610526000 (.leaf 7594857270) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7976208240 (.node 7798550760 (.node 7759752000 (.leaf 7717968720) .empty) (.node 7914947040 (.leaf 7837349520) .empty)) (.node 8219368080 (.node 8147739600 (.leaf 7992544560) .empty) (.node 8326810800 (.leaf 8264135880) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7682154480 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7001683920 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5587021440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8935652880 (.node 8486346960 (.node 8438730300 (.leaf 8401695120) (.leaf 8444021040)) (.node 8846117280 (.leaf 8613324720) .empty)) (.node 9282603330 (.node 9078909840 (.leaf 8962513560) .empty) (.node 9389299920 (.leaf 9311702400) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9599269680 (.node 9502169040 (.node 9489720240 (.leaf 9486296820) .empty) (.node 9586820880 (.leaf 9544494960) .empty)) (.node 9660891240 (.node 9622092480 (.leaf 9602693100) .empty) (.node 9777287520 (.leaf 9699690000) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9434945520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10475665200 (.node 10126476360 (.node 10010080080 (.leaf 9854885040) .empty) (.node 10242872640 (.leaf 10153337040) .empty)) (.node 10650259620 (.node 10644968880 (.leaf 10549178640) .empty) (.node 10708457760 (.leaf 10687294800) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 11290439160 (.node 11096445360 (.node 10941250320 (.leaf 10824854040) .empty) (.node 11251640400 (.leaf 11174042880) .empty)) (.node 11406835440 (.node 11371021200 (.leaf 11329237920) .empty) (.node 11494132650 (.leaf 11478463920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 10762179120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9806386590 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 11979863280 (.node 11787768720 (.node 11745442800 (.leaf 11639628000) .empty) (.node 11872420560 (.leaf 11814222420) .empty)) (.node 12105213120 (.node 12087306000 (.leaf 11988816840) .empty) (.node 12310618320 (.leaf 12117465360) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 12696148080 (.node 12474942480 (.node 12420167760 (.leaf 12365393040) .empty) (.node 12687194520 (.leaf 12570798240) .empty)) (.node 12861788940 (.node 12845916720 (.leaf 12803590800) .empty) (.node 12930568560 (.leaf 12888242640) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 12338005680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 13269175920 (.node 13122149040 (.node 13113980880 (.leaf 13036383360) .empty) (.node 13191578400 (.leaf 13181878710) .empty)) (.node 13424370960 (.node 13385572200 (.leaf 13304990160) .empty) (.node 13705661970 (.leaf 13501968480) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 14031042480 (.node 13946390640 (.node 13913832240 (.leaf 13851157320) .empty) (.node 14025751740 (.leaf 13988716560) .empty)) (.node 14522674320 (.node 14200346160 (.leaf 14045151120) .empty) (.node 14665931280 (.leaf 14549535000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 13734761040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 12958785840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 11562030480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8380532160 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 15131516400 (.node 15053918880 (.node 14898723840 (.leaf 14821126320) (.leaf 14976321360)) (.node 15089190480 (.leaf 15073318260) .empty)) (.node 15241065840 (.node 15238959120 (.leaf 15186291120) .empty) (.node 15286711440 (.leaf 15247912680) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 15713497800 (.node 15393408030 (.node 15364308960 (.leaf 15350615280) .empty) (.node 15695119440 (.leaf 15597101520) .empty)) (.node 15847801200 (.node 15829894080 (.leaf 15740358480) .empty) (.node 15917191290 (.leaf 15907491600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 15295840560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 16456643280 (.node 16237281060 (.node 16231990320 (.leaf 16189664400) .empty) (.node 16411875480 (.leaf 16295479200) .empty)) (.node 16761064320 (.node 16683466800 (.leaf 16528271760) .empty) (.node 16993856880 (.leaf 16838661840) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 17332464240 (.node 17263406160 (.node 17226649440 (.leaf 17110253160) .empty) (.node 17290138320 (.leaf 17284847580) .empty)) (.node 17604937350 (.node 17459442000 (.leaf 17374790160) .empty) (.node 17692234560 (.leaf 17674327440) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 17065485360 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 16062686640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 18171513360 (.node 18061963920 (.node 17925027120 (.leaf 17808630840) .empty) (.node 18157819680 (.leaf 18116738640) .empty)) (.node 18274215960 (.node 18268089840 (.leaf 18226288080) .empty) (.node 18390612240 (.leaf 18283169520) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 18856197360 (.node 18545807280 (.node 18475264080 (.leaf 18448810380) .empty) (.node 18701002320 (.leaf 18623404800) .empty)) (.node 18999454320 (.node 18972593640 (.leaf 18892011600) .empty) (.node 19292683410 (.leaf 19088989920) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 18432938160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 19575738000 (.node 19496376900 (.node 19476977520 (.leaf 19438178760) .empty) (.node 19533412080 (.leaf 19500853680) .empty)) (.node 19787367600 (.node 19612773180 (.leaf 19608296400) .empty) (.node 19836376560 (.leaf 19816466670) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 20563342800 (.node 20252952720 (.node 20217138480 (.leaf 20136556440) .empty) (.node 20485745280 (.leaf 20408147760) .empty)) (.node 20676211920 (.node 20660339700 (.leaf 20633886000) .empty) (.node 20825980560 (.leaf 20718537840) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 20020160160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 19321782480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 17769832080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 21184122960 (.node 20992411440 (.node 20937636720 (.leaf 20841060240) (.leaf 20951330400)) (.node 21101960880 (.leaf 21047186160) .empty)) (.node 21416915520 (.node 21339318000 (.leaf 21300519240) .empty) (.node 21504212730 (.leaf 21434822640) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 21882500640 (.node 21776685840 (.node 21734359920 (.leaf 21707906220) .empty) (.node 21824302500 (.leaf 21819011760) .empty)) (.node 22027995990 (.node 21998896920 (.leaf 21960098160) .empty) (.node 22115293200 (.leaf 22043664720) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 21649708080 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 22652506800 (.node 22409346960 (.node 22348085760 (.leaf 22270488240) .empty) (.node 22580878320 (.leaf 22425683280) .empty)) (.node 22813670880 (.node 22759949520 (.leaf 22697274600) .empty) (.node 22871869020 (.leaf 22834833840) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 23368791600 (.node 23201658480 (.node 23046463440 (.leaf 22919485680) .empty) (.node 23279256000 (.leaf 23261348880) .empty)) (.node 23512048560 (.node 23414030640 (.leaf 23395652280) .empty) (.node 23744841120 (.leaf 23715742050) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 22877159760 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 22192890720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 24035831820 (.node 23922858960 (.node 23868084240 (.leaf 23822438640) .empty) (.node 24019959600 (.leaf 23977633680) .empty)) (.node 24210426240 (.node 24132828720 (.leaf 24055231200) .empty) (.node 24326822520 (.leaf 24288023760) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 25078107600 (.node 24676011360 (.node 24586475760 (.leaf 24559615080) .empty) (.node 24982317360 (.leaf 24908803920) .empty)) (.node 25195317840 (.node 25120433520 (.leaf 25083398340) .empty) (.node 25374389040 (.leaf 25257992760) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 24443218800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 25917571680 (.node 25723577880 (.node 25684779120 (.leaf 25607181600) .empty) (.node 25839974160 (.leaf 25804159920) .empty)) (.node 25995169200 (.node 25987001040 (.leaf 25927271370) .empty) (.node 26150364240 (.leaf 26072766720) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 26421955560 (.node 26263233360 (.node 26247361140 (.leaf 26220907440) .empty) (.node 26413002000 (.leaf 26305559280) .empty)) (.node 26688982320 (.node 26538351840 (.leaf 26520444720) .empty) (.node 26771144400 (.leaf 26743757040) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 26178581520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 25403488110 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 23813309520 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 20834934120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 14690435760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 21 31 10475665200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (31 * (maximumGapScale / 10) : ℕ) 8846117280 =
      [0, 2327925600, 3491888400, 5121436320, 6285399120, 7216569360, 12803590800, 13269175920, 15364308960, 16295479200, 19787367600, 20252952720, 20951330400, 24443218800, 26072766720, 27935107200, 29331862560, 32823750960, 34220506320, 44696171520, 44696171520] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 31 8846117280 = 10475665200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 21 31 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 21 31 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 21 31 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 21 31 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 21 31 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 21 31 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 21 31 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 21 31 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 21 31 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 21 31 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 21 31 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 21 31 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 21 31 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 21 31 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 21 31 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 21 31 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 21 31 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 21 31 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 21 31 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 21 31 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 21 31 20 phases = true := by
  decide +kernel

theorem exactSample_21_31 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((31 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 21 31 (by decide) 10475665200 8846117280 phases ?_ phasesBound witnessGap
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
