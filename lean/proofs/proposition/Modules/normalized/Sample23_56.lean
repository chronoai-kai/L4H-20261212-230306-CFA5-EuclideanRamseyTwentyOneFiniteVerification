import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 294053760 (.node 211629600 (.node 155195040 (.node 33256080 (.leaf 0) .empty) (.leaf 199536480)) (.node 246486240 (.leaf 232792560) (.leaf 290990700))) (.node 465585120 (.node 413853440 (.leaf 336255920) (.leaf 426786360)) (.node 550236960 (.leaf 532097280) (.leaf 698377680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1064194560 (.node 888844320 (.node 823727520 (.node 787913280 (.leaf 775975200) .empty) (.leaf 853572720)) (.node 989368380 (.leaf 931170240) (.leaf 1034633600))) (.node 1263731040 (.node 1122881760 (.leaf 1086365280) (.leaf 1125164040)) (.node 1396755360 (.leaf 1293292000) (.leaf 1430011440))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 731633760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1862340480 (.node 1687746060 (.node 1629547920 (.node 1608384960 (.leaf 1596291840) .empty) (.leaf 1655413760)) (.node 1762572240 (.leaf 1733011280) (.leaf 1823541720))) (.node 2095133040 (.node 1946992320 (.leaf 1928852640) (.leaf 1999277280)) (.node 2172730560 (.leaf 2148854400) (.leaf 2184668640))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2483120640 (.node 2327925600 (.node 2250328080 (.leaf 2240628390) (.leaf 2285599680)) (.node 2401439040 (.leaf 2386123740) (.leaf 2460949920))) (.node 2690047360 (.node 2521919400 (.leaf 2519637120) (.leaf 2624207040)) (.node 2939006070 (.leaf 2793510720) (.leaf 2948705760))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2220482880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1551950400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3325608000 (.node 3159327600 (.node 3084501420 (.node 3052169120 (.leaf 3026303280) .empty) (.leaf 3112068960)) (.node 3259095840 (.leaf 3220297080) (.leaf 3310827520))) (.node 3509795520 (.node 3396032640 (.leaf 3343747680) (.leaf 3491888400)) (.node 3569485920 (.leaf 3545609760) (.leaf 3581424000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4272428160 (.node 3918674760 (.node 3782879100 (.node 3724680960 (.leaf 3682355040) .empty) (.leaf 3857705280)) (.node 4020962400 (.leaf 4009205200) (.leaf 4190266080))) (.node 4389802560 (.node 4335761430 (.leaf 4306662360) (.leaf 4345461120)) (.node 4448924480 (.leaf 4423058640) (.leaf 4481256780))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3637383750 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5034139110 (.node 4888643760 (.node 4707582880 (.node 4655851200 (.leaf 4617052440) .empty) (.leaf 4722363360)) (.node 4942365120 (.leaf 4906550880) (.leaf 4966241280))) (.node 5148823680 (.node 5079110400 (.leaf 5054924160) (.leaf 5121436320)) (.node 5254460640 (.leaf 5219454240) (.leaf 5315430120))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5930084160 (.node 5742216480 (.node 5587021440 (.leaf 5417717760) (.leaf 5669183520)) (.node 5786557920 (.leaf 5756325120) (.leaf 5845679840))) (.node 6267492000 (.node 6119118720 (.leaf 6052606560) (.leaf 6207801600)) (.node 6303306240 (.leaf 6285399120) (.leaf 6339120480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5328363040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4556082960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2993047200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14071016960 (.node 6725118400 (.node 6518191680 (.node 6475865760 (.leaf 6451679520) .empty) (.leaf 6545579040)) (.node 6828581760 (.leaf 6814473120) (.leaf 6983776800))) (.node 14277943680 (.node 14200346160 (.leaf 14100577920) (.leaf 14239144920)) (.node 14384129760 (.leaf 14374940580) (.leaf 14433138720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14898723840 (.node 14597462880 (.node 14576395680 (.node 14540581440 (.leaf 14510736240) .empty) (.leaf 14588333760)) (.node 14782327560 (.leaf 14632675200) (.leaf 14814072000))) (.node 15073318260 (.node 15015120120 (.leaf 14950455520) (.leaf 15053918880)) (.node 15131516400 (.leaf 15117822720) (.leaf 15152679360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14504767200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15626200590 (.node 15480705240 (.node 15364308960 (.node 15331052880 (.leaf 15209113920) .empty) (.leaf 15467772320)) (.node 15497333280 (.leaf 15491286720) (.leaf 15597101520))) (.node 15901522560 (.node 15829894080 (.leaf 15771695940) (.leaf 15865708320)) (.node 15937336800 (.leaf 15907491600) (.leaf 15985089120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16450674240 (.node 16295479200 (.node 16179082920 (.leaf 16029430560) (.leaf 16210827360)) (.node 16347210880 (.leaf 16324578270) (.leaf 16361991360))) (.node 16561527840 (.node 16491515040 (.leaf 16470073620) (.leaf 16549434720)) (.node 16727808240 (.leaf 16605869280) (.leaf 16761064320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15994218240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 15164772480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 17202144960 (.node 16993856880 (.node 16888042080 (.node 16877460600 (.leaf 16870613760) .empty) (.leaf 16894088640)) (.node 17060369040 (.leaf 17022955950) (.leaf 17168451300))) (.node 17304246960 (.node 17262463680 (.leaf 17226649440) (.leaf 17298277920)) (.node 17537039520 (.leaf 17381844480) (.leaf 17575838280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 18002624640 (.node 17758746720 (.node 17743966240 (.leaf 17721333630) (.leaf 17747009280)) (.node 17866828980 (.leaf 17847429600) (.leaf 17946190080))) (.node 18267369120 (.node 18183685520 (.leaf 18157819680) (.leaf 18261283040)) (.node 18284797440 (.leaf 18274215960) (.leaf 18290844000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17692234560 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 18972593640 (.node 18695033280 (.node 18623404800 (.node 18457124400 (.leaf 18419711310) .empty) (.leaf 18659219040)) (.node 18882063200 (.leaf 18701002320) (.leaf 18933794880))) (.node 19155502080 (.node 19140721600 (.leaf 19088989920) (.leaf 19143764640)) (.node 19399380000 (.leaf 19309530240) (.leaf 19502843360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 19984345920 (.node 19687599360 (.node 19670971320 (.leaf 19580440880) (.leaf 19681552800)) (.node 19853879760 (.leaf 19787367600) (.leaf 19942562640))) (.node 20186440560 (.node 20055974400 (.leaf 20020160160) (.leaf 20097757680)) (.node 20330550240 (.leaf 20252952720) (.leaf 20352720960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19554575040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18390612240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 16864527680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6362996640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 20899598720 (.node 20640940320 (.node 20537476960 (.node 20485745280 (.leaf 20369349000) .empty) (.leaf 20552257440)) (.node 20884818240 (.leaf 20796135360) (.leaf 20896555680))) (.node 21084354720 (.node 21067726680 (.leaf 20951330400) (.leaf 21078308160)) (.node 21158257120 (.leaf 21106525440) (.leaf 21184122960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 21882500640 (.node 21749476320 (.node 21583195920 (.node 21416915520 (.leaf 21381101280) .empty) (.leaf 21649708080)) (.node 21766104360 (.leaf 21755522880) (.leaf 21856634800))) (.node 22192890720 (.node 22094130240 (.leaf 22037695680) (.leaf 22127545440)) (.node 22293311040 (.leaf 22281573600) (.leaf 22296354080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 21339318000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 22838175360 (.node 22736073360 (.node 22503280800 (.node 22464482040 (.leaf 22348085760) .empty) (.leaf 22555012480)) (.node 22777856640 (.leaf 22742042400) (.leaf 22813670880))) (.node 23046463440 (.node 22979951280 (.leaf 22871869020) (.leaf 23017364370)) (.node 23152278240 (.leaf 23146231680) (.leaf 23162859720))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 23678328960 (.node 23478792480 (.node 23279256000 (.leaf 23175792640) (.leaf 23434451040)) (.node 23570246700 (.leaf 23490885600) (.leaf 23589646080))) (.node 23861237400 (.node 23715742050 (.leaf 23693109440) (.leaf 23744841120)) (.node 24010889760 (.leaf 23900036160) (.leaf 24046102080))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 23169706560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 22318986690 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 24443218800 (.node 24210426240 (.node 24138797760 (.node 24132828720 (.leaf 24102983520) .empty) (.leaf 24174612000)) (.node 24376706640 (.leaf 24268624380) (.leaf 24414119730))) (.node 24566461920 (.node 24549033600 (.leaf 24542987040) (.leaf 24559615080)) (.node 24676011360 (.leaf 24572548000) (.leaf 24709267440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 25141596480 (.node 24967002060 (.node 24908803920 (.node 24887640960 (.leaf 24875547840) .empty) (.leaf 24945560640)) (.node 25089864800 (.leaf 24986401440) (.leaf 25112497410))) (.node 25442857440 (.node 25257992760 (.leaf 25226248320) (.leaf 25407645120)) (.node 25499738880 (.leaf 25451986560) (.leaf 25529584080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 24831206400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 25956370440 (.node 25762376640 (.node 25665379740 (.node 25656190560 (.leaf 25607181600) .empty) (.leaf 25723577880)) (.node 25939742400 (.leaf 25839974160) (.leaf 25945788960))) (.node 26227961760 (.node 26072766720 (.leaf 25969303360) (.leaf 26106022800)) (.node 26284396320 (.leaf 26272303200) (.leaf 26305559280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 26860680000 (.node 26538351840 (.node 26486620160 (.leaf 26363757420) (.leaf 26499553080)) (.node 26804400480 (.leaf 26623003680) (.leaf 26848741920))) (.node 26961611040 (.node 26926339440 (.leaf 26896494240) (.leaf 26932308480)) (.node 27062135100 (.leaf 27003936960) (.leaf 27107400320))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 26319252960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 25535553120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 24055231200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 27681151680 (.node 27469522080 (.node 27336497760 (.node 27197930760 (.leaf 27195648480) .empty) (.leaf 27366058720)) (.node 27624717120 (.leaf 27502778160) (.leaf 27669058560))) (.node 27763575840 (.node 27716008320 (.leaf 27702314640) (.leaf 27760512780)) (.node 27835338960 (.leaf 27805778000) (.leaf 27896308440))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 28323094800 (.node 28221621120 (.node 28167899760 (.node 28019759040 (.leaf 28001619360) .empty) (.leaf 28201155840)) (.node 28257435360 (.leaf 28245497280) (.leaf 28293249600))) (.node 28474205760 (.node 28400692320 (.leaf 28358366400) (.leaf 28458890460)) (.node 28533716640 (.leaf 28504155680) (.leaf 28555887360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 27935107200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 29124935840 (.node 29011772790 (.node 28762814080 (.node 28733253120 (.leaf 28594686120) .empty) (.leaf 28866277440)) (.node 29065813920 (.leaf 29021472480) (.leaf 29099070000))) (.node 29331862560 (.node 29232094320 (.leaf 29157268140) (.leaf 29293063800)) (.node 29416514400 (.leaf 29398374720) (.leaf 29468799360))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 29855645820 (.node 29710150470 (.node 29642252640 (.leaf 29618376480) (.leaf 29654190720)) (.node 29755121760 (.leaf 29719850160) (.leaf 29797447680))) (.node 30093729120 (.node 29991441480 (.leaf 29930472000) (.leaf 30081971920)) (.node 30263032800 (.leaf 30159569440) (.leaf 30345194880))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 29564655120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 28592403840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 30780349600 (.node 30581591040 (.node 30521691200 (.node 30495825360 (.leaf 30462569280) .empty) (.leaf 30554023500)) (.node 30689819160 (.leaf 30628849680) (.leaf 30728617920))) (.node 30961410480 (.node 30813269760 (.leaf 30795130080) (.leaf 30865554720)) (.node 31015131840 (.leaf 30979317600) (.leaf 31039008000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 31327227360 (.node 31151877120 (.node 31106905830 (.leaf 31077806760) (.leaf 31127690880)) (.node 31252401180 (.leaf 31194203040) (.leaf 31292220960))) (.node 31490484480 (.node 31401129760 (.leaf 31388196840) (.leaf 31478727280)) (.node 31741950240 (.leaf 31659788160) (.leaf 31805283510))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 31050946080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 32280568320 (.node 32025605040 (.node 31892580720 (.node 31859324640 (.leaf 31829091840) .empty) (.leaf 31918446560)) (.node 32125373280 (.leaf 32086574520) (.leaf 32191885440))) (.node 32411887200 (.node 32358165840 (.leaf 32340258720) (.leaf 32376072960)) (.node 32524446240 (.leaf 32435763360) (.leaf 32548632480))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 33315201920 (.node 32901348480 (.node 32797885120 (.leaf 32618345760) (.leaf 32887239840)) (.node 33211738560 (.leaf 33056543520) (.leaf 33225847200))) (.node 33588640800 (.node 33494741280 (.leaf 33399606240) (.leaf 33522128640)) (.node 33737014080 (.leaf 33677323680) (.leaf 33754921200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 32590958400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 31814983200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 30408528150 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 27159132000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 20358767520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 23 56 12570798240) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (56 * (maximumGapScale / 10) : ℕ) 6983776800 =
      [0, 0, 5587021440, 5587021440, 8380532160, 8380532160, 13967553600, 13967553600, 18623404800, 20020160160, 20020160160, 22348085760, 22348085760, 24210426240, 24210426240, 31194203040, 31194203040, 33522128640, 33522128640, 40971490560, 40971490560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 56 6983776800 = 12570798240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 23 56 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 23 56 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 23 56 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 23 56 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 23 56 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 23 56 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 23 56 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 23 56 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 23 56 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 23 56 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 23 56 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 23 56 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 23 56 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 23 56 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 23 56 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 23 56 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 23 56 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 23 56 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 23 56 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 23 56 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 23 56 20 phases = true := by
  decide +kernel

theorem exactSample_23_56 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((56 : ℕ) : ℝ)/10) =
      ((12570798240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 23 56 (by decide) 12570798240 6983776800 phases ?_ phasesBound witnessGap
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
