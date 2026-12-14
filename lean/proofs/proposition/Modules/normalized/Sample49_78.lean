import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1150269120 (.node 859541760 (.node 620780160 (.node 465585120 (.leaf 436486050) .empty) (.leaf 737176440)) (.node 1105764660 (.leaf 931170240) (.leaf 1110241440))) (.node 1775043270 (.node 1396755360 (.leaf 1345023680) (.leaf 1474352880)) (.node 2211529320 (.leaf 1862340480) (.leaf 2285599680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3052169120 (.node 2454903360 (.node 2412577440 (.leaf 2370251520) (.leaf 2444321880)) (.node 2793510720 (.leaf 2690047360) (.leaf 2916033120))) (.node 3259095840 (.node 3181498320 (.leaf 3103900800) (.leaf 3210086880)) (.node 3545609760 (.leaf 3491888400) (.leaf 3550086540))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2327925600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4655851200 (.node 4035071040 (.node 3916392480 (.leaf 3782879100) (.leaf 3957473520)) (.node 4190266080 (.leaf 4151467320) (.leaf 4397192800))) (.node 4888643760 (.node 4763293920 (.leaf 4759314560) (.leaf 4811046240)) (.node 5121436320 (.leaf 5094048960) (.leaf 5587021440))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6595789200 (.node 6104338240 (.node 5980978080 (.leaf 5858612760) (.leaf 6052606560)) (.node 6466460000 (.leaf 6227200980) (.leaf 6518191680))) (.node 6983776800 (.node 6828581760 (.leaf 6682515840) (.leaf 6896479590)) (.node 7216569360 (.leaf 7198662240) (.leaf 7449361920))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5742216480 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3724680960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8173605440 (.node 7660991520 (.node 7576339680 (.node 7565758200 (.leaf 7534013760) .empty) (.leaf 7618665600)) (.node 7914947040 (.leaf 7860172320) (.leaf 8147739600))) (.node 8380532160 (.node 8235036810 (.leaf 8225337120) (.leaf 8302934640)) (.node 8535727200 (.leaf 8416346400) (.leaf 8613324720))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9634030560 (.node 9078909840 (.node 9001312320 (.leaf 8919630720) (.leaf 9027178160)) (.node 9213684480 (.leaf 9156507360) (.leaf 9272903640))) (.node 9932482560 (.node 9880750880 (.leaf 9777287520) (.leaf 9884730240)) (.node 10242872640 (.leaf 10010080080) (.leaf 10626295680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8904315420 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11581429860 (.node 10980049080 (.node 10863652800 (.leaf 10734323600) (.leaf 10941250320)) (.node 11174042880 (.leaf 11102414400) (.leaf 11348637300))) (.node 11950018080 (.node 11639628000 (.leaf 11587896320) (.leaf 11803952160)) (.node 12320098560 (.leaf 12105213120) (.leaf 12338005680))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12824753760 (.node 12687194520 (.node 12570798240 (.leaf 12441469040) (.leaf 12655450080)) (.node 12740101920 (.leaf 12697776000) (.leaf 12782427840))) (.node 13356473130 (.node 13269175920 (.leaf 12919987080) (.leaf 13295041760)) (.node 13501968480 (.leaf 13392419040) (.leaf 13537782720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12415603200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10708457760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7491687840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14755466880 (.node 14394339960 (.node 14122748640 (.node 14025751740 (.leaf 14019285280) .empty) (.leaf 14200346160)) (.node 14665931280 (.leaf 14570075520) (.leaf 14695030350))) (.node 15217282080 (.node 14923228320 (.leaf 14898723840) (.leaf 15002187200)) (.node 15726430720 (.leaf 15364308960) (.leaf 15829894080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17071454400 (.node 16605869280 (.node 16062686640 (.leaf 16033587570) (.leaf 16295479200)) (.node 16709332640 (.leaf 16702866180) (.leaf 16761064320))) (.node 17433576160 (.node 17226649440 (.leaf 17190835200) (.leaf 17336198880)) (.node 17537039520 (.leaf 17459442000) (.leaf 17808630840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15973151040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18408519360 (.node 18030841920 (.node 17946190080 (.leaf 17903864160) (.leaf 17988516000)) (.node 18313014720 (.leaf 18041423400) (.leaf 18390612240))) (.node 18659219040 (.node 18513855360 (.leaf 18416478080) (.leaf 18623404800)) (.node 18972593640 (.leaf 18778599840) (.leaf 19088989920))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20123623520 (.node 19787367600 (.node 19554575040 (.leaf 19147188060) (.leaf 19748568840)) (.node 20020160160 (.leaf 19876903200) (.leaf 20102322240))) (.node 20926825920 (.node 20718537840 (.leaf 20485745280) (.leaf 20847867040)) (.node 21094587360 (.leaf 20951330400) (.leaf 21155023890))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19140721600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17861538240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22192890720 (.node 21649708080 (.node 21455714280 (.leaf 21279978720) (.leaf 21572110560)) (.node 21727305600 (.leaf 21701439760) (.leaf 21824302500))) (.node 22555012480 (.node 22348085760 (.leaf 22312271520) (.leaf 22493581110)) (.node 22813670880 (.leaf 22580878320) (.leaf 23025300480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23512048560 (.node 23194604160 (.node 23152278240 (.leaf 23109952320) (.leaf 23162859720)) (.node 23408585200 (.leaf 23279256000) (.leaf 23434451040))) (.node 24046102080 (.node 23744841120 (.leaf 23529955680) (.leaf 23900036160)) (.node 24210426240 (.leaf 24132828720) (.leaf 24262157920))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23067626400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25223758560 (.node 24908803920 (.node 24747639840 (.leaf 24676011360) (.leaf 24870005160)) (.node 25115730640 (.leaf 24986401440) (.leaf 25141596480))) (.node 25965324000 (.node 25839974160 (.leaf 25607181600) (.leaf 25917571680)) (.node 26072766720 (.leaf 25969303360) (.leaf 26577150600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27314327040 (.node 26945738820 (.node 26812225440 (.leaf 26771144400) (.leaf 26930423520)) (.node 27224477280 (.leaf 27183008160) (.leaf 27236729520))) (.node 27615017430 (.node 27469522080 (.leaf 27433707840) (.leaf 27547119600)) (.node 27676448800 (.leaf 27624717120) (.leaf 27702314640))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 26693546880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24501416940 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21220879680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13657163520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 28633484880 (.node 28284296040 (.node 28231388640 (.node 28038570560 (.leaf 27989881920) .empty) (.leaf 28273714560)) (.node 28358366400 (.leaf 28316040480) (.leaf 28400692320))) (.node 29021472480 (.node 28866277440 (.leaf 28651392000) (.leaf 28953574650)) (.node 29331862560 (.leaf 29254265040) (.leaf 29383594240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 30379429080 (.node 29991441480 (.node 29797447680 (.leaf 29745716000) (.leaf 29869076160)) (.node 30263032800 (.leaf 30107837760) (.leaf 30292131870))) (.node 31039008000 (.node 30756005280 (.leaf 30728617920) (.leaf 30961410480)) (.node 31090739680 (.leaf 31086760320) (.leaf 31194203040))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 29622853260 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 32299967700 (.node 31892580720 (.node 31698586920 (.leaf 31659788160) (.leaf 31814983200)) (.node 32067175140 (.leaf 31933661760) (.leaf 32125373280))) (.node 32668555920 (.node 32358165840 (.leaf 32304444480) (.leaf 32590958400)) (.node 32797885120 (.leaf 32746153440) (.leaf 32934021120))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 33638524920 (.node 33437476800 (.node 33395150880 (.leaf 33228074880) (.leaf 33405732360)) (.node 33522128640 (.leaf 33479802720) (.leaf 33564454560))) (.node 34699785120 (.node 34375701360 (.leaf 33987713760) (.leaf 34453298880)) (.node 34744289580 (.leaf 34739812800) (.leaf 34918884000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 33056543520 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 31452861440 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 72523836000 (.node 35957496960 (.node 35413568190 (.node 35384469120 (.leaf 35229274080) .empty) (.leaf 35850054240)) (.node 72193080960 (.leaf 36082846800) (.leaf 72398486160))) (.node 73252058880 (.node 73067764770 (.leaf 72631278720) (.leaf 73096863840)) (.node 73562448960 (.leaf 73329656400) (.leaf 73737043380))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 74916878400 (.node 74105631600 (.node 73795241520 (.leaf 73781547840) (.leaf 74028034080)) (.node 74842808040 (.leaf 74493619200) (.leaf 74874552480))) (.node 75075600600 (.node 75001530240 (.leaf 74959204320) (.leaf 75043856160)) (.node 75424789440 (.leaf 75253258080) (.leaf 75812777040))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 73741520160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 76782746040 (.node 76181365260 (.node 76123167120 (.leaf 76006770840) (.leaf 76176888480)) (.node 76588752240 (.leaf 76355959680) (.leaf 76666349760))) (.node 77394572640 (.node 77287129920 (.leaf 76821544800) (.leaf 77390593280)) (.node 77519922480 (.leaf 77442324960) (.leaf 77725327680))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 78858479700 (.node 78489891480 (.node 78218300160 (.leaf 78189201090) (.leaf 78373495200)) (.node 78683885280 (.leaf 78612256800) (.leaf 78735616960))) (.node 79227067920 (.node 79097738720 (.leaf 78902984160) (.leaf 79149470400)) (.node 79615055520 (.leaf 79527758310) (.leaf 79829940960))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 77752715040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 75890374560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 35151676560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80546225760 (.node 80207618400 (.node 80165292480 (.node 80122966560 (.leaf 80080640640) .empty) (.leaf 80197036920)) (.node 80442762400 (.leaf 80249944320) (.leaf 80491451040))) (.node 80934213360 (.node 80804884160 (.leaf 80779018320) (.leaf 80856615840)) (.node 81011810880 (.leaf 80962801920) (.leaf 81167005920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 81942981120 (.node 81669107520 (.node 81298324800 (.leaf 81256855680) (.leaf 81535594140)) (.node 81787786080 (.leaf 81710188560) (.leaf 81904182360))) (.node 82516008960 (.node 82408566240 (.leaf 82149907840) (.leaf 82512029600)) (.node 82641358800 (.leaf 82563761280) (.leaf 82874151360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 81244603440 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 84348504240 (.node 83805321600 (.node 83611327800 (.leaf 83494931520) (.leaf 83733693120)) (.node 84219175040 (.leaf 83979916020) (.leaf 84270906720))) (.node 84736491840 (.node 84581296800 (.leaf 84435230880) (.leaf 84649194630)) (.node 84969284400 (.leaf 84951377280) (.leaf 85046881920))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 85612887360 (.node 85318473240 (.node 85244402880 (.leaf 85202076960) (.leaf 85286728800)) (.node 85371380640 (.leaf 85329054720) (.leaf 85413706560))) (.node 85978052160 (.node 85900454640 (.leaf 85667662080) (.leaf 85926320480)) (.node 86055649680 (.leaf 85987751850) (.leaf 86133247200))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 85072747760 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 83339736480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 87025618680 (.node 86779893200 (.node 86657030460 (.leaf 86288442240) (.leaf 86754027360)) (.node 86909222400 (.leaf 86831624880) (.leaf 86966399520))) (.node 87386745600 (.node 87260453280 (.leaf 87201354240) (.leaf 87326309070)) (.node 87530002560 (.leaf 87413606280) (.leaf 87633465920))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 88732764120 (.node 88487038640 (.node 88379010720 (.leaf 87995587680) (.leaf 88461172800)) (.node 88616367840 (.leaf 88604429760) (.leaf 88693965360))) (.node 89334144900 (.node 88926757920 (.leaf 88855129440) (.leaf 89101352340)) (.node 89392343040 (.leaf 89340611360) (.leaf 89702733120))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 87762795120 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 90492816960 (.node 90168318240 (.node 90072813600 (.leaf 90064854880) (.leaf 90090720720)) (.node 90439909560 (.leaf 90323513280) (.leaf 90450491040))) (.node 90672702120 (.node 90577468800 (.leaf 90535142880) (.leaf 90619794720)) (.node 91047756800 (.leaf 91021890960) (.leaf 91145134080))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 92322790560 (.node 91772000320 (.node 91409878560 (.leaf 91290497760) (.leaf 91720268640)) (.node 91875463680 (.leaf 91778466780) (.leaf 92185853760))) (.node 92651438880 (.node 92447745390 (.leaf 92418646320) (.leaf 92508181920)) (.node 92969997120 (.leaf 92754902240) (.leaf 93117024000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 91254683520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 89857928160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 86169061440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 79847848080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 27935107200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 78 27935107200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (78 * (maximumGapScale / 10) : ℕ) 93117024000 =
      [0, 0, 2793510720, 2793510720, 13501968480, 13501968480, 21416915520, 21416915520, 32125373280, 32125373280, 42368245920, 42368245920, 55404629280, 55404629280, 83339736480, 83339736480, 86598832320, 86598832320, 104756652000, 107084577600, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 78 93117024000 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 78 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 78 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 78 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 78 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 78 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 78 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 78 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 78 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 78 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 78 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 78 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 78 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 78 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 78 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 78 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 78 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 78 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 78 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 78 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 78 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 78 20 phases = true := by
  decide +kernel

theorem exactSample_49_78 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 78 (by decide) 27935107200 93117024000 phases ?_ phasesBound witnessGap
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
