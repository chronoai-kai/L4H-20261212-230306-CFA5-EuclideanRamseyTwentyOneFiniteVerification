import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 199536480 (.node 58198140 (.node 33256080 (.leaf 0) (.leaf 35814240)) (.node 143256960 (.leaf 126977760) .empty)) (.node 343062720 (.node 296281440 (.leaf 232792560) (.leaf 301260960)) (.node 365816880 (.leaf 349188840) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 677214720 (.node 640179540 (.node 492972480 (.leaf 465585120) (.leaf 532097280)) (.node 669278610 (.leaf 665121600) .empty)) (.node 859541760 (.node 775975200 (.leaf 698377680) (.leaf 798145920)) (.node 964426320 (.leaf 931170240) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 387987600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1227451680 (.node 1086365280 (.node 1058148000 (.leaf 989368380) (.leaf 1074427200)) (.node 1163962800 (.leaf 1130706720) .empty)) (.node 1319157840 (.node 1280359080 (.leaf 1249728480) (.leaf 1296987120)) (.node 1424142720 (.leaf 1396755360) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1707145440 (.node 1608384960 (.node 1596291840 (.leaf 1513151640) (.leaf 1600448850)) (.node 1629547920 (.leaf 1615854240) .empty)) (.node 1898154720 (.node 1790712000 (.leaf 1729316160) (.leaf 1862340480)) (.node 1989318240 (.leaf 1920538620) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1463267520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 966984480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2327925600 (.node 2180898720 (.node 2061876960 (.leaf 2017535520) (.leaf 2095133040)) (.node 2228157360 (.leaf 2211529320) .empty)) (.node 2444321880 (.node 2370251520 (.leaf 2355312960) (.leaf 2394437760)) (.node 2531619090 (.leaf 2527462080) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2851708860 (.node 2721882240 (.node 2560718160 (.leaf 2547024480) (.leaf 2638315680)) (.node 2829324960 (.leaf 2793510720) .empty)) (.node 2948705760 (.node 2909907000 (.leaf 2860022880) (.leaf 2920488480)) (.node 3026303280 (.leaf 2993047200) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2539555200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3375492120 (.node 3301421760 (.node 3159327600 (.leaf 3142699560) (.leaf 3259095840)) (.node 3336693360 (.leaf 3325608000) .empty)) (.node 3478194720 (.node 3462789330 (.leaf 3458632320) (.leaf 3470725440)) (.node 3545609760 (.leaf 3491888400) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 3851658720 (.node 3760495200 (.node 3669906240 (.leaf 3653052480) (.leaf 3724680960)) (.node 3791193120 (.leaf 3782879100) .empty)) (.node 4018734720 (.node 3924217440 (.leaf 3879876000) (.leaf 3957473520)) (.node 4090497840 (.leaf 4073869800) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 3569485920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3087564480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2005597440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 4409364960 (.node 4267863600 (.node 4232592000 (.leaf 4190266080) (.leaf 4256778240)) (.node 4401895680 (.leaf 4306662360) .empty)) (.node 4589339040 (.node 4476780000 (.leaf 4423058640) (.leaf 4584222720)) (.node 4655851200 (.leaf 4601076480) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 4925400480 (.node 4811046240 (.node 4722363360 (.leaf 4714049340) (.leaf 4782828960)) (.node 4888643760 (.leaf 4855387680) .empty)) (.node 5034139110 (.node 5005040040 (.leaf 4966241280) (.leaf 5021668080)) (.node 5163762240 (.leaf 5121436320) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 4691665440 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 5520509280 (.node 5354228880 (.node 5237832600 (.leaf 5199033840) (.leaf 5276631360)) (.node 5515392960 (.leaf 5407950240) .empty)) (.node 5645219580 (.node 5544695520 (.leaf 5532246720) (.leaf 5587021440)) (.node 5713999200 (.leaf 5653533600) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 5952838320 (.node 5856570720 (.node 5786557920 (.leaf 5742216480) (.leaf 5819814000)) (.node 5936210280 (.leaf 5897411520) .empty)) (.node 6119118720 (.node 6052606560 (.leaf 5965309350) (.leaf 6094932480)) (.node 6207801600 (.leaf 6169002840) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 5723958240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 5187948480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 6475865760 (.node 6446563200 (.node 6339120480 (.leaf 6285399120) (.leaf 6401795400)) (.node 6463416960 (.leaf 6451679520) .empty)) (.node 6645169440 (.node 6576389820 (.leaf 6518191680) (.leaf 6584703840)) (.node 6673386720 (.leaf 6655128480) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 7026102720 (.node 6896479590 (.node 6828581760 (.leaf 6763236480) (.leaf 6867380520)) (.node 6983776800 (.leaf 6925578660) .empty)) (.node 7162848000 (.node 7100173080 (.leaf 7050288960) (.leaf 7138971840)) (.node 7270290720 (.leaf 7216569360) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 6717728160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 7576339680 (.node 7449361920 (.node 7382849760 (.leaf 7377733440) (.leaf 7407036000)) (.node 7515874080 (.leaf 7507560060) .empty)) (.node 7759752000 (.node 7604556960 (.leaf 7586298720) (.leaf 7694406720)) (.node 7827649830 (.leaf 7778010240) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 8147739600 (.node 7981459200 (.node 7914947040 (.leaf 7856748900) (.leaf 7957272960)) (.node 8094018240 (.leaf 8031343320) .empty)) (.node 16528271760 (.node 16450674240 (.leaf 16428503520) .empty) (.node 16557370830 (.leaf 16549434720) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 7848434880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 7332965640 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 6231677760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 4102968870 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 16877460600 (.node 16733676960 (.node 16605869280 (.leaf 16586469900) (.leaf 16694552160)) (.node 16838661840 (.leaf 16761064320) .empty)) (.node 16930368000 (.node 16916259360 (.leaf 16883586720) (.leaf 16925388480)) (.node 16993856880 (.leaf 16975949760) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 17226649440 (.node 17190835200 (.node 17099671680 (.leaf 17083392480) (.leaf 17168451300)) (.node 17197550370 (.leaf 17193393360) .empty)) (.node 17480604960 (.node 17381844480 (.leaf 17359673760) (.leaf 17459442000)) (.node 17517640140 (.leaf 17492698080) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 17027112960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 17861538240 (.node 17825258880 (.node 17790252480 (.leaf 17692234560) (.leaf 17808630840)) (.node 17856558720 (.leaf 17847429600) .empty)) (.node 18014562720 (.node 17925027120 (.leaf 17907120000) (.leaf 17958283200)) (.node 18099621540 (.leaf 18048270240) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 18390612240 (.node 18242471520 (.node 18128720610 (.leaf 18124563600) (.leaf 18157819680)) (.node 18313014720 (.leaf 18290844000) .empty)) (.node 18468209760 (.node 18423868320 (.leaf 18411775200) (.leaf 18448810380)) (.node 18721422720 (.leaf 18623404800) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 18122005440 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 17537039520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 18889453440 (.node 18792708480 (.node 18778599840 (.leaf 18756429120) (.leaf 18787728960)) (.node 18856197360 (.leaf 18838290240) .empty)) (.node 19055733840 (.node 18972593640 (.leaf 18945732960) (.leaf 18979440480)) (.node 19088989920 (.leaf 19059890850) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 19554575040 (.node 19342945440 (.node 19244184960 (.leaf 19222014240) (.leaf 19321782480)) (.node 19399380000 (.leaf 19379980620) .empty)) (.node 19687599360 (.node 19662017760 (.leaf 19628088480) (.leaf 19670971320)) (.node 19769460480 (.leaf 19723878720) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 19173641760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 20020160160 (.node 19910610720 (.node 19876903200 (.leaf 19820623680) (.leaf 19903763880)) (.node 19991061090 (.leaf 19986904080) .empty)) (.node 20175355200 (.node 20104812000 (.leaf 20102322240) (.leaf 20153184480)) (.node 20274115680 (.leaf 20252952720) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 20602141560 (.node 20485745280 (.node 20330550240 (.leaf 20319464880) (.leaf 20369349000)) (.node 20593188000 (.leaf 20559258720) .empty)) (.node 20718537840 (.node 20655048960 (.leaf 20618769600) (.leaf 20700630720)) (.node 20796135360 (.leaf 20751793920) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 20311150860 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 19787367600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 18739801080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 21035982240 (.node 20922231330 (.node 20841780960 (.leaf 20834934120) (.leaf 20918074320)) (.node 21033492480 (.leaf 20951330400) .empty)) (.node 21242321100 (.node 21106525440 (.leaf 21084354720) (.leaf 21184122960)) (.node 21261720480 (.leaf 21250635120) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 21631800960 (.node 21549939840 (.node 21524358240 (.leaf 21465924480) (.leaf 21533311800)) (.node 21586219200 (.leaf 21562410870) .empty)) (.node 21766104360 (.node 21682964160 (.leaf 21649708080) (.leaf 21727305600)) (.node 21964662720 (.leaf 21882500640) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 21416915520 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 22192890720 (.node 22156374240 (.node 22037695680 (.leaf 22015524960) (.leaf 22115293200)) (.node 22181805360 (.leaf 22173491340) .empty)) (.node 22464482040 (.node 22397094720 (.leaf 22348085760) (.leaf 22455528480)) (.node 22493581110 (.leaf 22481110080) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 22895832960 (.node 22697274600 (.node 22580878320 (.leaf 22562971200) (.leaf 22658475840)) (.node 22813670880 (.leaf 22736073360) .empty)) (.node 23046463440 (.node 22946695200 (.leaf 22898322720) (.leaf 22968865920)) (.node 23104661580 (.leaf 23087544480) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 22517389440 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 21967152480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 23424751350 (.node 23386698720 (.node 23279256000 (.leaf 23124060960) (.leaf 23303760480)) (.node 23412280320 (.leaf 23395652280) .empty)) (.node 23628444840 (.node 23494141440 (.leaf 23448559680) (.leaf 23512048560)) (.node 23744841120 (.leaf 23667243600) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 24055231200 (.node 24018714720 (.node 23877865440 (.leaf 23861237400) (.leaf 23977633680)) (.node 24044145840 (.leaf 24035831820) .empty)) (.node 24326822520 (.node 24234930720 (.leaf 24210426240) (.leaf 24317868960)) (.node 24365621280 (.leaf 24355921590) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 23829492960 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 24760663200 (.node 24591359520 (.node 24542987040 (.leaf 24443218800) (.leaf 24559615080)) (.node 24676011360 (.leaf 24598413840) .empty)) (.node 24949884960 (.node 24809035680 (.leaf 24792407640) (.leaf 24908803920)) (.node 24975316080 (.leaf 24967002060) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 25316190900 (.node 25287091830 (.node 25141596480 (.leaf 25034153760) (.leaf 25249039200)) (.node 25307876880 (.leaf 25296791520) .empty)) (.node 25490785320 (.node 25474157280 (.leaf 25374389040) .empty) (.node 25607181600 (.leaf 25522529760) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 24986401440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 24385020660 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 23112975600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 20808073440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 16561527840 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 15 2 7449361920) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (15 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 6285399120 =
      [0, 2327925600, 2327925600, 3026303280, 3026303280, 10475665200, 10475665200, 11872420560, 14200346160, 14200346160, 15364308960, 15364308960, 20485745280, 24676011360, 24676011360, 26771144400, 26771144400, 28167899760, 30263032800, 30263032800, 32125373280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 15 2 6285399120 = 7449361920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 15 2 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 15 2 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 15 2 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 15 2 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 15 2 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 15 2 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 15 2 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 15 2 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 15 2 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 15 2 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 15 2 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 15 2 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 15 2 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 15 2 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 15 2 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 15 2 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 15 2 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 15 2 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 15 2 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 15 2 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 15 2 20 phases = true := by
  decide +kernel

theorem exactSample_15_2 :
    ramseyMaxGap ((15 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((7449361920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 15 2 (by decide) 7449361920 6285399120 phases ?_ phasesBound witnessGap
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
