import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 764889840 (.node 543182640 (.node 465585120 (.node 447678000 (.leaf 0) .empty) (.leaf 519306480)) (.node 698377680 (.leaf 598609440) (.leaf 722882160))) (.node 1290940560 (.node 1086365280 (.leaf 905304400) (.leaf 1267426160)) (.node 1460244240 (.leaf 1396755360) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2327925600 (.node 1958196240 (.node 1793872080 (.leaf 1707145440) (.leaf 1876034160)) (.node 2061876960 (.leaf 2040358320) (.leaf 2095133040))) (.node 2793510720 (.node 2494206000 (.leaf 2405523120) (.leaf 2560718160)) (.node 2926535040 (.leaf 2883046320) (.leaf 3026303280))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1701176400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3703518000 (.node 3414290880 (.node 3336693360 (.leaf 3259095840) (.leaf 3358864080)) (.node 3534214320 (.leaf 3491888400) (.leaf 3687924240))) (.node 4064916240 (.node 3791193120 (.leaf 3724680960) (.leaf 4035071040)) (.node 4190266080 (.leaf 4112668560) (.leaf 4223522160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 9777287520 (.node 9466897440 (.node 4655851200 (.leaf 4474790320) (.leaf 9411470640)) (.node 9577751040 (.leaf 9544494960) (.leaf 9756124560))) (.node 10094731920 (.node 9925428240 (.leaf 9829019200) (.leaf 10045894320)) (.node 10442409120 (.leaf 10276128720) (.leaf 10475665200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4267863600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3052169120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 11432701280 (.node 11227764240 (.node 10889518640 (.node 10708457760 (.leaf 10553262720) .empty) (.leaf 11174042880)) (.node 11307067200 (.leaf 11251640400) (.leaf 11406835440))) (.node 11975883920 (.node 11639628000 (.leaf 11613762160) (.leaf 11794823040)) (.node 12105213120 (.leaf 11999398320) (.leaf 12168702000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12913140240 (.node 12415603200 (.node 12338005680 (.leaf 12182810640) (.leaf 12409634160)) (.node 12748816080 (.leaf 12570798240) (.leaf 12830978160))) (.node 13202663760 (.node 13036383360 (.leaf 12995302320) (.leaf 13113980880)) (.node 13489716240 (.leaf 13398505120) (.leaf 13501968480))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 12171725280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14242672080 (.node 13967553600 (.node 13734761040 (.leaf 13657163520) (.leaf 13901041440)) (.node 14073368400 (.leaf 14067321840) (.leaf 14122748640))) (.node 14665931280 (.node 14433138720 (.leaf 14277943680) (.leaf 14459004560)) (.node 14821126320 (.leaf 14773374000) (.leaf 14845002480))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15752296560 (.node 15364308960 (.node 15002187200 (.leaf 14931979920) (.leaf 15183248080)) (.node 15545369840 (.leaf 15425570160) (.leaf 15597101520))) (.node 15955243920 (.node 15829894080 (.leaf 15796638000) (.leaf 15907491600)) (.node 16026872400 (.leaf 15985089120) (.leaf 16147338480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14898723840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13591504080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 10524674160 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17208742320 (.node 16605869280 (.node 16485945840 (.node 16316642160 (.leaf 16295479200) .empty) (.leaf 16528271760)) (.node 16683466800 (.leaf 16661296080) (.leaf 17093625120))) (.node 17692234560 (.node 17459442000 (.leaf 17226649440) (.leaf 17525954160)) (.node 17925027120 (.leaf 17847429600) (.leaf 17958283200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18571673120 (.node 18308450160 (.node 18221308560 (.leaf 18157819680) (.leaf 18226288080)) (.node 18472774320 (.leaf 18390612240) (.leaf 18559915920))) (.node 18856197360 (.node 18752734000 (.leaf 18623404800) (.leaf 18822941280)) (.node 19088989920 (.leaf 18933794880) (.leaf 19114855760))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18028490480 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20252952720 (.node 19572482160 (.node 19476977520 (.leaf 19321782480) (.leaf 19554575040)) (.node 20119928400 (.leaf 19687599360) (.leaf 20175355200))) (.node 20552257440 (.node 20464582320 (.leaf 20326466160) (.leaf 20485745280)) (.node 20754352080 (.leaf 20633886000) (.leaf 20796135360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21779037280 (.node 21184122960 (.node 20984586480 (.leaf 20951330400) (.leaf 21028927920)) (.node 21416915520 (.leaf 21235854640) (.leaf 21597976400))) (.node 21960098160 (.node 21882500640 (.leaf 21849244560) (.leaf 21936222000)) (.node 22015524960 (.leaf 22007850480) (.leaf 22115293200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20873732880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19255270320 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22891268400 (.node 22707856080 (.node 22503280800 (.leaf 22348085760) (.leaf 22538552400)) (.node 22813670880 (.leaf 22713902640) (.leaf 22880183040))) (.node 23189720400 (.node 23118091920 (.leaf 23046463440) (.leaf 23124060960)) (.node 23291508240 (.leaf 23279256000) (.leaf 23578560720))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24371590320 (.node 23868084240 (.node 23744841120 (.leaf 23703760080) (.leaf 23785922160)) (.node 24210426240 (.leaf 23950246320) (.leaf 24365621280))) (.node 24612522480 (.node 24598413840 (.leaf 24443218800) (.leaf 24609499200)) (.node 24781826160 (.leaf 24676011360) (.leaf 24805340560))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23667243600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25529584080 (.node 25227362160 (.node 25141596480 (.leaf 24986401440) (.leaf 25167462320)) (.node 25374389040 (.leaf 25348523200) (.leaf 25474157280))) (.node 25891705840 (.node 25607181600 (.leaf 25553460240) (.leaf 25640437680)) (.node 26227961760 (.leaf 26072766720) (.leaf 26305559280))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27025099920 (.node 26735330160 (.node 26686492560 (.leaf 26505095760) (.leaf 26693546880)) (.node 26952205280 (.leaf 26855796240) (.leaf 27003936960))) (.node 27369753840 (.node 27236729520 (.leaf 27203473440) (.leaf 27314327040)) (.node 27935107200 (.leaf 27917200080) (.leaf 28012704720))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 26338815360 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24951129840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22322219920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16228967040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 28929766320 (.node 28666740960 (.node 28374826480 (.node 28234411920 (.leaf 28192404240) .empty) (.leaf 28555887360)) (.node 28866277440 (.leaf 28736948240) (.leaf 28918009120))) (.node 29181232080 (.node 29170698480 (.leaf 29099070000) (.leaf 29176667520)) (.node 29345556240 (.leaf 29263394160) (.leaf 29427718320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 30128258160 (.node 29797447680 (.node 29564655120 (.leaf 29531399040) (.leaf 29642252640)) (.node 29963728080 (.leaf 29875045200) (.leaf 30030240240))) (.node 30396057120 (.node 30280939920 (.leaf 30263032800) (.leaf 30352568400)) (.node 30521691200 (.leaf 30495825360) (.leaf 30728617920))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 29461191760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 31504593120 (.node 31003736400 (.node 30883812960 (.leaf 30828386160) (.leaf 30961410480)) (.node 31194203040 (.leaf 31173040080) (.leaf 31260715200))) (.node 31693044240 (.node 31582190640 (.leaf 31534438320) (.leaf 31659788160)) (.node 31944312400 (.leaf 31737385680) (.leaf 32125373280))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 33077706480 (.node 32716308240 (.node 32590958400 (.leaf 32557702320) (.leaf 32668555920)) (.node 32990031360 (.leaf 32746153440) (.leaf 33056543520))) (.node 33416313840 (.node 33247010160 (.leaf 33093300240) (.leaf 33366933600)) (.node 33444531120 (.leaf 33422360400) (.leaf 33522128640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 32306434160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 30806215440 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 34658704080 (.node 34220506320 (.node 33987713760 (.node 33898178160 (.leaf 33854689440) .empty) (.leaf 34091177120)) (.node 34375701360 (.leaf 34287018480) (.leaf 34453298880))) (.node 34918884000 (.node 34823028240 (.leaf 34740866160) (.leaf 34905190320)) (.node 35074079040 (.leaf 35029154160) (.leaf 35080048080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 35875920080 (.node 35384469120 (.node 35317956960 (.leaf 35306871600) (.leaf 35320980240)) (.node 35513798320 (.leaf 35490283920) (.leaf 35694859200))) (.node 36238041840 (.node 36082846800 (.leaf 36016334640) (.leaf 36182615040)) (.node 36315639360 (.leaf 36261918000) (.leaf 36333546480))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 35151676560 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 37443787920 (.node 37047273120 (.node 36936419520 (.leaf 36880992720) (.leaf 37014017040)) (.node 37298541280 (.leaf 37246809600) (.leaf 37394950320))) (.node 37911931200 (.node 37564254000 (.leaf 37515416400) (.leaf 37712394720)) (.node 37994196240 (.leaf 37945187280) (.leaf 38022784800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 39264345120 (.node 38776589280 (.node 38697286320 (.leaf 38643564960) (.leaf 38721162480)) (.node 38942869680 (.leaf 38876357520) (.leaf 39083284240))) (.node 39638224080 (.node 39468920400 (.leaf 39445406000) (.leaf 39574735200)) (.node 39652332720 (.leaf 39641247360) (.leaf 39807527760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 38177979840 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 36781224480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 33754921200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 40583502960 (.node 40218338160 (.node 40040320320 (.node 39930050160 (.leaf 39885125280) .empty) (.leaf 40136176080)) (.node 40382662320 (.leaf 40300500240) (.leaf 40505905440))) (.node 40971490560 (.node 40738698000 (.leaf 40672185840) (.leaf 40868027200)) (.node 41204283120 (.leaf 41061026160) (.leaf 41437075680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 41928526640 (.node 41712194160 (.node 41542890480 (.leaf 41536843920) (.leaf 41592270720)) (.node 41881497840 (.leaf 41747465760) (.leaf 41902660800))) (.node 42242896080 (.node 42135453360 (.leaf 41969172960) (.leaf 42213050880)) (.node 42368245920 (.leaf 42290648400) (.leaf 42401502000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 41514673200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 43299416160 (.node 43014891920 (.node 42833831040 (.leaf 42652770160) (.leaf 42895092240)) (.node 43221818640 (.leaf 43066623600) (.leaf 43266160080))) (.node 43496394480 (.node 43424766000 (.leaf 43377013680) (.leaf 43454611200)) (.node 43698489120 (.leaf 43616860560) (.leaf 43765001280))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 44563147200 (.node 44130818160 (.node 43997793840 (.leaf 43955467920) (.leaf 44075391360)) (.node 44230586400 (.leaf 44152988880) (.leaf 44437513120))) (.node 44830946160 (.node 44678264400 (.leaf 44606635920) (.leaf 44696171520)) (.node 44995476240 (.leaf 44928964080) (.leaf 45161756640))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 43786164240 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 42471709280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 46029438000 (.node 45613648080 (.node 45427805280 (.leaf 45394549200) (.leaf 45498012560)) (.node 45777972240 (.leaf 45695810160) (.leaf 45860134320))) (.node 46292463360 (.node 46092926880 (.leaf 46041195200) (.leaf 46222256080)) (.node 46558512000 (.leaf 46403316960) (.leaf 46584377840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 47722474800 (.node 47042004240 (.node 46946499600 (.leaf 46791304560) (.leaf 47024097120)) (.node 47589450480 (.leaf 47157121440) (.leaf 47644877280))) (.node 48103408080 (.node 47934104400 (.leaf 47795988240) (.leaf 47955267360)) (.node 48265657440 (.leaf 48223874160) (.leaf 48454108560))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 46724792400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 49429620240 (.node 49067498480 (.node 48653645040 (.leaf 48620388960) (.leaf 48886437600)) (.node 49352022720 (.leaf 49318766640) (.leaf 49405744080))) (.node 49731842160 (.node 49584815280 (.leaf 49485047040) (.leaf 49610681120)) (.node 49817607840 (.leaf 49791742000) (.leaf 49972802880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 50515985520 (.node 50283192960 (.node 50177378160 (.leaf 50153863760) (.leaf 50183424720)) (.node 50349705120 (.leaf 50346681840) (.leaf 50360790480))) (.node 50748778080 (.node 50593583040 (.leaf 50587614000) (.leaf 50659242480)) (.node 51173282160 (.leaf 51091120080) (.leaf 51214363200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 50008074480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 48498450000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 45316951680 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 39879156240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28167899760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 40 59 20452489200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (40 * maximumGapScale : ℕ) 21
      (59 * (maximumGapScale / 10) : ℕ) 17093625120 =
      [0, 3990729600, 5487253200, 8513556480, 11340323280, 12404517840, 23445536400, 24642755280, 28201155840, 30595593600, 36747968400, 37280065680, 38577052800, 45394549200, 48420852480, 51879484800, 54806019840, 62288637840, 63884929680, 84337418880, 84337418880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 40 59 17093625120 = 20452489200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 40 59 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 40 59 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 40 59 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 40 59 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 40 59 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 40 59 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 40 59 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 40 59 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 40 59 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 40 59 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 40 59 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 40 59 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 40 59 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 40 59 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 40 59 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 40 59 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 40 59 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 40 59 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 40 59 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 40 59 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 40 59 20 phases = true := by
  decide +kernel

theorem exactSample_40_59 :
    ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((20452489200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 40 59 (by decide) 20452489200 17093625120 phases ?_ phasesBound witnessGap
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
