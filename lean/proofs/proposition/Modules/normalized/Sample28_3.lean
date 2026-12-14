import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 517316800 (.node 317444400 (.node 77597520 (.leaf 0) (.leaf 232792560)) (.node 453332880 (.leaf 376049520) (.leaf 465585120))) (.node 949077360 (.node 775975200 (.leaf 670990320) (.leaf 931170240)) (.node 1047566520 (.leaf 957036080) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1474352880 (.node 1319157840 (.node 1199777040 (.leaf 1163962800) (.leaf 1215694480)) (.node 1396755360 (.leaf 1375592400) .empty)) (.node 1862340480 (.node 1714199760 (.leaf 1629547920) (.leaf 1772804880)) (.node 2067745680 (.leaf 1914072160) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1086365280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2612449840 (.node 2487204720 (.node 2327925600 (.leaf 2172730560) (.leaf 2483120640)) (.node 2596532400 (.leaf 2560718160) .empty)) (.node 2793510720 (.node 2741779040 (.leaf 2715913200) (.leaf 2772347760)) (.node 3026303280 (.leaf 2871108240) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3569485920 (.node 3449562480 (.node 3169560240 (.leaf 3110955120) (.leaf 3259095840)) (.node 3491888400 (.leaf 3464501040) .empty)) (.node 3883960080 (.node 3724680960 (.leaf 3608284680) (.leaf 3879876000)) (.node 3993287760 (.leaf 3957473520) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3108465360 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2095133040 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4505220720 (.node 4190266080 (.node 4138534400 (.leaf 4112668560) (.leaf 4169103120)) (.node 4423058640 (.leaf 4267863600) .empty)) (.node 4846317840 (.node 4566315600 (.leaf 4507710480) (.leaf 4655851200)) (.node 4966241280 (.leaf 4888643760) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5535289760 (.node 5390043120 (.node 5276631360 (.leaf 5121436320) (.leaf 5354228880)) (.node 5509423920 (.leaf 5405960560) .empty)) (.node 5901976080 (.node 5664618960 (.leaf 5587021440) (.leaf 5819814000)) (.node 5917831920 (.leaf 5904465840) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5005040040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6518191680 (.node 6285399120 (.node 6213770640 (.leaf 6052606560) (.leaf 6243073200)) (.node 6401795400 (.leaf 6362996640) .empty)) (.node 6802715920 (.node 6750984240 (.leaf 6673386720) (.leaf 6786798480)) (.node 6942695760 (.leaf 6906179280) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7449361920 (.node 7301221200 (.node 7216569360 (.leaf 7061374320) (.leaf 7298731440)) (.node 7320032720 (.leaf 7314587280) .empty)) (.node 7682154480 (.node 7610526000 (.leaf 7604556960) (.leaf 7639828560)) (.node 7798550760 (.leaf 7759752000) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6983776800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5963070960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4009205200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8613324720 (.node 8339451120 (.node 8183553840 (.leaf 8147739600) (.leaf 8199471280)) (.node 8458129680 (.leaf 8380532160) .empty)) (.node 9001312320 (.node 8716788080 (.leaf 8697976560) (.leaf 8846117280)) (.node 9036583920 (.leaf 9007281360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9580309200 (.node 9348459120 (.node 9195306120 (.leaf 9156507360) (.leaf 9311702400)) (.node 9544494960 (.leaf 9375191280) .empty)) (.node 9984214240 (.node 9777287520 (.leaf 9736206480) (.leaf 9854885040)) (.node 10094731920 (.leaf 10010080080) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9078909840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10708457760 (.node 10433339280 (.node 10398067680 (.leaf 10242872640) (.leaf 10404036720)) (.node 10553262720 (.leaf 10475665200) .empty)) (.node 10941250320 (.node 10771946640 (.leaf 10745214480) (.leaf 10776926160)) (.node 11132961840 (.leaf 10977064560) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 11756024280 (.node 11406835440 (.node 11251640400 (.leaf 11227764240) (.leaf 11380969600)) (.node 11639628000 (.leaf 11510298800) .empty)) (.node 11872420560 (.node 11800792080 (.leaf 11794823040) (.leaf 11830094640)) (.node 12105213120 (.leaf 11950018080) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 11174042880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10113543440 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 12779086320 (.node 12624519600 (.node 12338005680 (.leaf 12173681520) (.leaf 12570798240)) (.node 12777724960 (.leaf 12648395760) .empty)) (.node 13036383360 (.node 12907054160 (.leaf 12803590800) (.leaf 12958785840)) (.node 13191578400 (.leaf 13152779640) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 13605431840 (.node 13501968480 (.node 13269175920 (.leaf 13226850000) (.leaf 13346773440)) (.node 13570436880 (.leaf 13565457360) .empty)) (.node 14045151120 (.node 13967553600 (.leaf 13734761040) (.leaf 14021274960)) (.node 14200346160 (.leaf 14175841680) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13197547440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 14611156560 (.node 14562467920 (.node 14433138720 (.leaf 14355541200) (.leaf 14549535000)) (.node 14594302800 (.leaf 14588333760) .empty)) (.node 14898723840 (.node 14665931280 (.leaf 14623605360) (.leaf 14743528800)) (.node 14967192240 (.leaf 14962212720) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 15752296560 (.node 15441906480 (.node 15364308960 (.leaf 15300820080) (.leaf 15418030320)) (.node 15700564880 (.leaf 15597101520) .empty)) (.node 15985089120 (.node 15946290360 (.leaf 15829894080) (.leaf 15959223280)) (.node 16007911920 (.leaf 15991058160) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 15002187200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14303809520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12168702000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7914947040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 16697575440 (.node 16241757840 (.node 16140284160 (.leaf 16062686640) (.leaf 16209713520)) (.node 16358968080 (.leaf 16295479200) (.leaf 16398942560))) (.node 16993856880 (.node 16814785680 (.leaf 16761064320) (.leaf 16838661840)) (.node 17149051920 (.leaf 17097320240) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 17537039520 (.node 17381844480 (.node 17343045720 (.leaf 17304246960) (.leaf 17355978640)) (.node 17459442000 (.leaf 17404667280) .empty)) (.node 17692234560 (.node 17614637040 (.leaf 17606468880) (.leaf 17638513200)) (.node 18094330800 (.leaf 17755723440) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 17226649440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 18545807280 (.node 18445386960 (.node 18235417200 (.leaf 18211541040) (.leaf 18390612240)) (.node 18494075600 (.leaf 18468209760) .empty)) (.node 37427870480 (.node 37267972560 (.leaf 18623404800) (.leaf 37324407120)) (.node 37557199680 (.leaf 37479602160) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 37972574640 (.node 37712394720 (.node 37686528880 (.leaf 37616538960) (.leaf 37694487600)) (.node 37945187280 (.leaf 37867589760) .empty)) (.node 38267515440 (.node 38177979840 (.leaf 38126248160) (.leaf 38190232080)) (.node 38410772400 (.leaf 38326120560) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 37595998440 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 18157819680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39003335280 (.node 38876357520 (.node 38664727920 (.leaf 38643564960) (.leaf 38824625840)) (.node 38992753800 (.leaf 38953955040) .empty)) (.node 39091242960 (.node 39031552560 (.leaf 39013294320) (.leaf 39083284240)) (.node 39264345120 (.leaf 39109150080) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 40061483280 (.node 39807527760 (.node 39664270800 (.leaf 39574735200) (.leaf 39722875920)) (.node 40040320320 (.leaf 39962722800) .empty)) (.node 40273112880 (.node 40221381200 (.leaf 40195515360) (.leaf 40224103920)) (.node 40389509160 (.leaf 40350710400) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 39341942640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 40971490560 (.node 40487998320 (.node 40428307920 (.leaf 40410049680) (.leaf 40480039600)) (.node 40738698000 (.leaf 40505905440) .empty)) (.node 41359478160 (.node 41204283120 (.leaf 41061026160) (.leaf 41311725840)) (.node 41450769360 (.leaf 41437075680) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 41796846000 (.node 41669868240 (.node 41618136560 (.leaf 41592270720) (.leaf 41620859280)) (.node 41786264520 (.leaf 41747465760) .empty)) (.node 41884753680 (.node 41825063280 (.leaf 41806805040) (.leaf 41876794960)) (.node 42135453360 (.leaf 41902660800) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 41458238640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 40400090640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 38565967440 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 42989026080 (.node 42833831040 (.node 42601038480 (.leaf 42575172640) (.leaf 42708481200)) (.node 42854994000 (.leaf 42847524720) .empty)) (.node 43193601360 (.node 43066623600 (.leaf 43014891920) (.leaf 43144221120)) (.node 43273550320 (.leaf 43221818640) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 43997793840 (.node 43654731120 (.node 43377013680 (.leaf 43299416160) (.leaf 43532208720)) (.node 43971928000 (.leaf 43765001280) .empty)) (.node 44251749360 (.node 44230586400 (.leaf 44105236560) (.leaf 44244280080)) (.node 44385781440 (.leaf 44346982680) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 43281509040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 44696171520 (.node 44618574000 (.node 44540976480 (.leaf 44463378960) (.leaf 44590356720)) (.node 44678264400 (.leaf 44670305680) .empty)) (.node 45161756640 (.node 44928964080 (.leaf 44773769040) (.leaf 45051486480)) (.node 45368683360 (.leaf 45284999760) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 45860134320 (.node 45648504720 (.node 45627341760 (.leaf 45501991920) (.leaf 45641035440)) (.node 45782536800 (.leaf 45743738040) .empty)) (.node 46067061040 (.node 45987112080 (.leaf 45937731840) (.leaf 46015329360)) (.node 46092926880 (.leaf 46075019760) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 45394549200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 44411647280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 47024097120 (.node 46681755120 (.node 46325719440 (.leaf 46196390240) (.leaf 46558512000)) (.node 46898747280 (.leaf 46791304560) .empty)) (.node 47256889680 (.node 47140493400 (.leaf 47085358320) (.leaf 47179292160)) (.node 47383867440 (.leaf 47334487200) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 48188059920 (.node 47722474800 (.node 47567279760 (.leaf 47489682240) (.leaf 47593145600)) (.node 48078510480 (.leaf 47955267360) .empty)) (.node 48537248760 (.node 48420852480 (.leaf 48295502640) (.leaf 48482113680)) (.node 48653645040 (.leaf 48576047520) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 47463816400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 49352022720 (.node 48964035120 (.node 48860571760 (.leaf 48780622800) (.leaf 48886437600)) (.node 49119230160 (.leaf 48989900960) .empty)) (.node 49817607840 (.node 49584815280 (.leaf 49475265840) (.leaf 49692258000)) (.node 49972802880 (.leaf 49934004120) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 50748778080 (.node 50283192960 (.node 50177378160 (.leaf 50127997920) (.leaf 50257327120)) (.node 50515985520 (.leaf 50360790480) .empty)) (.node 51059168160 (.node 50854592880 (.leaf 50774643920) (.leaf 50981570640)) (.node 51214363200 (.leaf 51089013360) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 50050400400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 48731242560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 46170524400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 42368245920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 16020360720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 28 3 15131516400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (28 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 1862340480, 1862340480, 3026303280, 3026303280, 4655851200, 19787367600, 19787367600, 25141596480, 25141596480, 30961410480, 30961410480, 36548431920, 36548431920, 44696171520, 44696171520, 45860134320, 45860134320, 58663725120, 58663725120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 28 3 18623404800 = 15131516400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 28 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 28 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 28 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 28 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 28 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 28 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 28 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 28 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 28 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 28 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 28 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 28 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 28 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 28 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 28 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 28 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 28 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 28 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 28 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 28 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 28 3 20 phases = true := by
  decide +kernel

theorem exactSample_28_3 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 28 3 (by decide) 15131516400 18623404800 phases ?_ phasesBound witnessGap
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
