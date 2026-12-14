import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 989368380 (.node 504383880 (.node 232792560 (.node 129329200 (.leaf 99768240) .empty) (.leaf 432329040)) (.node 764889840 (.leaf 698377680) (.leaf 845404560))) (.node 1430011440 (.node 1241560320 (.node 1163962800 (.leaf 1097450640) .empty) (.leaf 1343034000)) (.node 1930808880 (.leaf 1733011280) (.leaf 1958196240))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2968105140 (.node 2473420950 (.node 2327925600 (.node 2250328080 (.leaf 2238390000) .empty) (.leaf 2353791440)) (.node 2772347760 (.leaf 2715913200) (.leaf 2860022880))) (.node 3449562480 (.node 3259095840 (.leaf 3110955120) (.leaf 3336693360)) (.node 3885845040 (.leaf 3788169840) (.leaf 3957473520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1978736760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5431826400 (.node 4888643760 (.node 4622595120 (.node 4423058640 (.leaf 4319595280) .empty) (.leaf 4694649960)) (.node 5035670640 (.leaf 4955155920) (.leaf 5354228880))) (.node 6148462320 (.node 5620277520 (.leaf 5533300080) (.leaf 6121074960)) (.node 6385167360 (.leaf 6169002840) (.leaf 6428656080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7526959440 (.node 7050288960 (.node 6663687030 (.node 6544057520 (.leaf 6518191680) .empty) (.leaf 6906179280)) (.node 7301221200 (.leaf 7158371220) (.leaf 7449361920))) (.node 8076111120 (.node 7798550760 (.leaf 7639828560) (.leaf 7978435920)) (.node 8319270960 (.leaf 8147739600) (.leaf 8480300400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6440594160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4290034320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9622092480 (.node 9078909840 (.node 8884916040 (.node 8812861200 (.leaf 8613324720) .empty) (.leaf 8971467120)) (.node 9145422000 (.leaf 9130641520) (.leaf 9544494960))) (.node 10618922160 (.node 10359268920 (.node 10311341040 (.leaf 10283953680) .empty) (.leaf 10575433440)) (.node 10734323600 (.leaf 10708457760) (.leaf 10853953110))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12168702000 (.node 11830094640 (.node 11491487280 (.node 11348637300 (.leaf 11240555040) .empty) (.leaf 11717225520)) (.node 11872420560 (.leaf 11843321490) (.leaf 12005444880))) (.node 12670566480 (.node 12338005680 (.leaf 12266377200) (.leaf 12509537040)) (.node 12803590800 (.leaf 12700127440) (.leaf 13003127280))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11096445360 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14474219760 (.node 13734761040 (.node 13320907600 (.node 13269175920 (.leaf 13161733200) .empty) (.leaf 13335688080)) (.node 13889956080 (.leaf 13812358560) (.leaf 13941687760))) (.node 14809188240 (.node 14549535000 (.leaf 14501607120) (.leaf 14765699520)) (.node 14924589680 (.leaf 14898723840) (.leaf 15538903380))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16528271760 (.node 16062686640 (.node 16020360720 (.node 15907491600 (.leaf 15793137360) .empty) (.leaf 16033587570)) (.node 16358968080 (.leaf 16195710960) (.leaf 16456643280))) (.node 17019722720 (.node 16860832560 (.leaf 16697575440) (.leaf 16993856880)) (.node 17193393360 (.leaf 17149051920) (.leaf 17265448200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15681753360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13075182120 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8509861360 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18664485840 (.node 18002624640 (.node 17525954160 (.node 17511173680 (.leaf 17459442000) .empty) (.leaf 17925027120)) (.node 18131953840 (.leaf 18080222160) (.leaf 18637098480))) (.node 19114855760 (.node 18999454320 (.node 18955965600 (.leaf 18739801080) .empty) (.leaf 19088989920)) (.node 19894810320 (.leaf 19729169460) (.leaf 19983403440))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21184122960 (.node 20549234160 (.node 20252952720 (.node 20223853650 (.leaf 20210626800) .empty) (.leaf 20385977040)) (.node 20887841520 (.leaf 20718537840) (.leaf 21051098640))) (.node 21455714280 (.node 21339318000 (.leaf 21209988800) (.leaf 21383659440)) (.node 21649708080 (.leaf 21542265360) (.leaf 21707906220))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20097757680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23146231680 (.node 22348085760 (.node 22270488240 (.node 22192890720 (.leaf 21998896920) .empty) (.leaf 22322219920)) (.node 22854751920 (.leaf 22827364560) (.leaf 22930067160))) (.node 23305121840 (.node 23267003760 (.leaf 23189720400) (.leaf 23279256000)) (.node 23434451040 (.leaf 23356853520) (.leaf 23919435540))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25078107600 (.node 24443218800 (.node 24400892880 (.node 24288023760 (.leaf 24171627480) .empty) (.leaf 24414119730)) (.node 24739500240 (.leaf 24576243120) (.leaf 24908803920))) (.node 25529584080 (.node 25374389040 (.leaf 25241364720) (.leaf 25400254880)) (.node 25732531440 (.leaf 25645980360) (.leaf 25898172300))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24085076400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21716220240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27336497760 (.node 26671376160 (.node 26512486000 (.node 26460754320 (.leaf 26383156800) .empty) (.leaf 26538351840)) (.node 27017630640 (.leaf 26990243280) (.leaf 27120333240))) (.node 27495387920 (.node 27457269840 (.leaf 27379986480) (.leaf 27469522080)) (.node 27624717120 (.leaf 27547119600) (.leaf 28109701620))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 58430932560 (.node 28633484880 (.node 28591158960 (.node 28478289840 (.leaf 28361893560) .empty) (.leaf 28604385810)) (.node 28929766320 (.leaf 28766509200) (.leaf 29099070000))) (.node 59129310240 (.node 58938843600 (.leaf 58502561040) (.leaf 59051712720)) (.node 59420300940 (.leaf 59277450960) (.leaf 59528383200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28275342480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 60409669320 (.node 60138078000 (.node 60034614640 (.node 59914985130 (.leaf 59672492880) .empty) (.leaf 60060480480)) (.node 60293273040 (.leaf 60150016080) (.leaf 60402822480))) (.node 60958394640 (.node 60636335760 (.leaf 60430209840) (.leaf 60655394800)) (.node 61146845760 (.leaf 61045372080) (.leaf 61224443280))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 62388406080 (.node 61956077040 (.node 61623516240 (.node 61399037700 (.leaf 61290955440) .empty) (.leaf 61690028400)) (.node 62259076880 (.leaf 62155613520) (.leaf 62288637840))) (.node 63241978800 (.node 62692827120 (.leaf 62621198640) (.leaf 63129109680)) (.node 63467717040 (.leaf 63319576320) (.leaf 63588183120))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 61276174960 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 59616058320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25906486320 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17351999280 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 64593088560 (.node 64250746560 (.node 63862758960 (.node 63806324400 (.leaf 63718649280) .empty) (.leaf 64105251210)) (.node 64354209920 (.leaf 64328344080) (.leaf 64483539120))) (.node 64949124240 (.node 64826601840 (.node 64620475920 (.leaf 64599935400) .empty) (.leaf 64845660880)) (.node 65148660720 (.leaf 65094619590) (.leaf 65235638160))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 66478903920 (.node 65813782320 (.node 65481221520 (.node 65466441040 (.leaf 65414709360) .empty) (.leaf 65589303780)) (.node 66345879600 (.leaf 65880294480) (.leaf 66449342960))) (.node 67243793760 (.node 66811464720 (.leaf 66578672160) (.leaf 66883093200)) (.node 67432244880 (.leaf 67319375760) (.leaf 67509842400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 65337111840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 68544476000 (.node 68053025040 (.node 67908915360 (.node 67800833100 (.leaf 67778449200) .empty) (.leaf 67996590480)) (.node 68335197840 (.leaf 68110202160) (.leaf 68518610160))) (.node 68790201480 (.node 68755967280 (.leaf 68673805200) (.leaf 68783354640)) (.node 69284885670 (.leaf 69139390320) (.leaf 69338926800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 70639609040 (.node 69779569860 (.node 69656707120 (.node 69604975440 (.leaf 69527377920) .empty) (.leaf 69671487600)) (.node 70070560560 (.leaf 70004048400) (.leaf 70536145680))) (.node 71434059840 (.node 70768938240 (.leaf 70691340720) (.leaf 71073359280)) (.node 71622510960 (.leaf 71506114680) (.leaf 71700108480))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 69425904240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 67657983120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 72734742080 (.node 72243291120 (.node 72099181440 (.node 71991099180 (.leaf 71968715280) .empty) (.leaf 72186856560)) (.node 72525463920 (.leaf 72300468240) (.leaf 72708876240))) (.node 73329656400 (.node 72973620720 (.node 72946233360 (.leaf 72864071280) .empty) (.leaf 72980467560)) (.node 73529192880 (.leaf 73475151750) (.leaf 73616170320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 74829875120 (.node 74194314480 (.node 73861753680 (.node 73846973200 (.leaf 73795241520) .empty) (.leaf 73969835940)) (.node 74511526320 (.leaf 74260826640) (.leaf 74726411760))) (.node 75624325920 (.node 74959204320 (.leaf 74881606800) (.leaf 75584068560)) (.node 75812777040 (.leaf 75696380760) (.leaf 75890374560))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 73717644000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 77386898160 (.node 77054337360 (.node 76433557200 (.node 76377122640 (.leaf 76158981360) .empty) (.leaf 76715730000)) (.node 77136499440 (.leaf 77109112080) (.leaf 77170733640))) (.node 77806436400 (.node 77665417830 (.leaf 77519922480) (.leaf 77719458960)) (.node 77985507600 (.leaf 77907910080) (.leaf 78037239280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 79774334640 (.node 78800281560 (.node 78451092720 (.node 78384580560 (.leaf 78160102020) .empty) (.leaf 78701792400)) (.node 79071872880 (.leaf 79020141200) (.leaf 79149470400))) (.node 80080640640 (.node 79886646840 (.leaf 79814592000) (.leaf 80003043120)) (.node 80158238160 (.leaf 80132372320) (.leaf 80228781360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 78052019760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 76038515280 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 71848249200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 81710188560 (.node 81299378160 (.node 80905996080 (.node 80623823280 (.leaf 80567388720) .empty) (.leaf 81244603440)) (.node 81360999720 (.leaf 81326765520) (.leaf 81577164240))) (.node 82175773680 (.node 81996702480 (.node 81909725040 (.leaf 81855683910) .empty) (.leaf 82098176160)) (.node 82242285840 (.leaf 82227505360) (.leaf 82350368100))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 84193309200 (.node 83262138960 (.node 83057934960 (.node 82892058480 (.leaf 82845052290) .empty) (.leaf 83210407280)) (.node 84004858080 (.leaf 83339736480) (.leaf 84076912920))) (.node 84539513520 (.node 84322638400 (.leaf 84270906720) (.leaf 84348504240)) (.node 84814089360 (.leaf 84757654800) (.leaf 85096262160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 82574846640 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 86540634180 (.node 85900454640 (.node 85551265800 (.node 85489644240 (.leaf 85462256880) .empty) (.leaf 85767430320)) (.node 86366039760 (.leaf 86099991120) (.leaf 86417771440))) (.node 87248201040 (.node 87035318370 (.leaf 86765112720) (.leaf 87082324560)) (.node 87452405040 (.leaf 87400673360) (.leaf 87530002560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 89004355440 (.node 88512904480 (.node 88383575280 (.node 88267179000 (.leaf 88195124160) .empty) (.leaf 88461172800)) (.node 88729779600 (.leaf 88538770320) (.leaf 88947920880))) (.node 89679910320 (.node 89625135600 (.leaf 89286528240) (.leaf 89652522960)) (.node 89957696400 (.leaf 89741531880) (.leaf 90090720720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 88021453520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 85434869520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 91720268640 (.node 91225584450 (.node 90608037520 (.node 90556305840 (.leaf 90531801360) .empty) (.leaf 90730900260)) (.node 91590939440 (.leaf 91272590640) (.leaf 91642671120))) (.node 92651438880 (.node 92385390240 (.leaf 92211719600) (.leaf 92457445080)) (.node 92729036400 (.leaf 92709637020) (.leaf 92832499760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 93931797960 (.node 93349816560 (.node 93150280080 (.node 93138186960 (.leaf 93000627720) .empty) (.leaf 93194621520)) (.node 93815401680 (.leaf 93476794320) (.leaf 93842789040))) (.node 94436181840 (.node 94154009040 (.leaf 94147962480) (.leaf 94280986800)) (.node 94722067440 (.leaf 94480523280) (.leaf 94746571920))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 92920045680 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 96899903100 (.node 95910534720 (.node 95415850530 (.node 95173358280 (.leaf 94921166340) .empty) (.leaf 95462856720)) (.node 96401985680 (.leaf 96358212720) (.leaf 96647711160))) (.node 97340546160 (.node 97022765840 (.leaf 96919302480) (.leaf 97074497520)) (.node 97540082640 (.leaf 97384887600) (.leaf 97667060400))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 98936838000 (.node 98344275120 (.node 98122064040 (.node 98033055120 (.leaf 98005667760) .empty) (.leaf 98338228560)) (.node 98626447920 (.leaf 98471252880) (.leaf 98670789360))) (.node 99363624360 (.node 99092033040 (.leaf 98988569680) (.leaf 99111432420)) (.node 99653122800 (.leaf 99606116610) (.leaf 100100800800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 97673106960 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 94798303600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90290257200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 80349247440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 63610567020 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 9 33987713760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 29099070000 =
      [0, 0, 33987713760, 33987713760, 35850054240, 35850054240, 59129310240, 59129310240, 67509842400, 75424789440, 75424789440, 86133247200, 86133247200, 110809258560, 110809258560, 119655375840, 119655375840, 134088514560, 134088514560, 136416440160, 136416440160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 9 29099070000 = 33987713760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 9 20 phases = true := by
  decide +kernel

theorem exactSample_61_9 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 9 (by decide) 33987713760 29099070000 phases ?_ phasesBound witnessGap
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
