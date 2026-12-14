import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 801841040 (.node 232792560 (.node 155195040 (.node 116396280 (.leaf 95855760) .empty) (.leaf 174594420)) (.node 359770320 (.leaf 310390080) (.leaf 543182640))) (.node 1463267520 (.node 1375592400 (.node 999638640 (.leaf 867681360) .empty) (.leaf 1396755360)) (.node 1883503440 (.leaf 1784742960) (.leaf 1903421520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3259095840 (.node 3103900800 (.node 3026303280 (.node 2767644880 (.leaf 2340177840) .empty) (.leaf 3092815440)) (.node 3181498320 (.leaf 3142699560) (.leaf 3200897700))) (.node 3724680960 (.node 3491888400 (.leaf 3425376240) (.leaf 3591656640)) (.node 3757937040 (.leaf 3750546800) (.leaf 3957473520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2250328080 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6158421360 (.node 5716350640 (.node 5387484960 (.node 5224899680 (.leaf 5011166160) .empty) (.leaf 5587021440)) (.node 6052606560 (.leaf 5720045760) (.leaf 6130204080))) (.node 6285399120 (.node 6207801600 (.leaf 6169002840) (.leaf 6227200980)) (.node 6699252560 (.leaf 6666332400) (.leaf 7174243440))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7932854160 (.node 7449361920 (.node 7349593680 (.node 7216569360 (.leaf 7190703520) .empty) (.leaf 7431454800)) (.node 7682154480 (.leaf 7515874080) (.leaf 7914947040))) (.node 8434253520 (.node 8183553840 (.leaf 8014715280) (.leaf 8190065520)) (.node 8613324720 (.leaf 8585937360) (.leaf 8665056400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7180755120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4733448720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9489720240 (.node 9195306120 (.node 9078909840 (.node 8935652880 (.leaf 8923714800) .empty) (.leaf 9156507360)) (.node 9253504260 (.leaf 9234104880) (.leaf 9311702400))) (.node 10165275120 (.node 9777287520 (.node 9647958320 (.leaf 9644263200) .empty) (.leaf 9936566640)) (.node 10630860240 (.leaf 10393503120) (.leaf 11273811120))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12221609400 (.node 11872420560 (.node 11639628000 (.node 11613762160 (.leaf 11606371920) .empty) (.leaf 11772652320)) (.node 12105213120 (.leaf 11938932720) (.leaf 12182810640))) (.node 12972894480 (.node 12338005680 (.leaf 12260408160) (.leaf 12607554960)) (.node 13243310080 (.leaf 13113980880) (.leaf 13480805520))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11406835440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14496627600 (.node 13967553600 (.node 13889956080 (.node 13579566000 (.leaf 13568480640) .empty) (.leaf 13901041440)) (.node 14226212000 (.leaf 13988716560) (.leaf 14355541200))) (.node 15209113920 (.node 15131516400 (.leaf 15004538640) (.leaf 15189714540)) (.node 15286711440 (.leaf 15247912680) (.leaf 15364308960))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16838661840 (.node 16029430560 (.node 15829894080 (.node 15696869760 (.leaf 15597101520) .empty) (.leaf 15863150160)) (.node 16172236080 (.leaf 16062686640) (.leaf 16195710960))) (.node 17692234560 (.node 17304246960 (.leaf 17076018960) (.leaf 17532955440)) (.node 17825258880 (.leaf 17821563760) (.leaf 17979801840))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15530589360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13501968480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8684953200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18784568880 (.node 18313014720 (.node 18274215960 (.node 18235417200 (.leaf 18216017820) .empty) (.leaf 18283169520)) (.node 18533869200 (.leaf 18390612240) (.leaf 18545807280))) (.node 19285968240 (.node 19035268560 (.node 18883584720 (.leaf 18804465680) .empty) (.leaf 19279456560)) (.node 19787367600 (.leaf 19536667920) (.leaf 19953648000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21184122960 (.node 20295278640 (.node 20203943760 (.node 20119928400 (.leaf 20038067280) .empty) (.leaf 20252952720)) (.node 20803189680 (.leaf 20770269520) (.leaf 21106525440))) (.node 21311100720 (.node 21261720480 (.leaf 21242321100) (.leaf 21300519240)) (.node 21494513040 (.leaf 21416915520) (.leaf 21753171440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20020160160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23744841120 (.node 23046463440 (.node 22348085760 (.node 22244622400 (.leaf 22082037120) .empty) (.leaf 22736073360)) (.node 23711585040 (.leaf 23227524320) (.leaf 23718975280))) (.node 24210426240 (.node 23977633680 (.leaf 23877865440) (.leaf 24044145840)) (.node 24288023760 (.leaf 24268624380) (.leaf 24326822520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26072766720 (.node 25129344240 (.node 24662317680 (.node 24443218800 (.leaf 24376706640) .empty) (.leaf 24701877200)) (.node 25684779120 (.leaf 25566100560) (.leaf 26006254560))) (.node 26601840720 (.node 26338815360 (.leaf 26093929680) (.leaf 26469883440)) (.node 26926339440 (.leaf 26667681040) (.leaf 27109751760))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24365621280 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21882500640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27800332560 (.node 27373666320 (.node 27314327040 (.node 27294927660 (.leaf 27236729520) .empty) (.leaf 27353125800)) (.node 27650582960 (.leaf 27617662800) (.leaf 27702314640))) (.node 28134643680 (.node 27968363280 (.leaf 27935107200) (.leaf 28125573840)) (.node 28300924080 (.leaf 28167899760) (.leaf 28400692320))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30263032800 (.node 29886983280 (.node 29409460080 (.node 29385583920 (.leaf 29280130880) .empty) (.leaf 29636283600)) (.node 30146636520 (.leaf 30137682960) (.leaf 30185435280))) (.node 61024906800 (.node 60758858160 (.leaf 60674206320) (.leaf 60991650720)) (.node 61224443280 (.leaf 61191187200) (.leaf 61333992720))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28633484880 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 63111288240 (.node 62336674400 (.node 61690028400 (.node 61457235840 (.leaf 61357467600) .empty) (.leaf 62000418480)) (.node 62692827120 (.leaf 62466003600) (.leaf 62943526800))) (.node 63397173840 (.node 63319576320 (.leaf 63194226480) (.leaf 63377774460)) (.node 63444926160 (.leaf 63435972600) (.leaf 63474771360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 65447965440 (.node 65115404640 (.node 64447724880 (.node 64197025200 (.leaf 63946325520) .empty) (.leaf 64949124240)) (.node 65281685040 (.leaf 65181916800) (.leaf 65414709360))) (.node 65782276560 (.node 65614245840 (.leaf 65457035280) (.leaf 65647501920)) (.node 65964946320 (.leaf 65932026160) (.leaf 66229483320))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 63695625840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 61353772480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27159132000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18157819680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 67112725680 (.node 66656269680 (.node 66462275880 (.node 66423477120 (.leaf 66345879600) .empty) (.leaf 66472857360)) (.node 66980768400 (.leaf 66914928080) (.leaf 67044257280))) (.node 67897830000 (.node 67509842400 (.node 67488679440 (.leaf 67243793760) .empty) (.leaf 67576354560)) (.node 68880731920 (.leaf 68016508560) (.leaf 68920291440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 69824074320 (.node 69313984740 (.node 69255786600 (.node 69216987840 (.leaf 69205902480) .empty) (.leaf 69294585360)) (.node 69538463280 (.leaf 69372182880) (.leaf 69604975440))) (.node 70707677040 (.node 69871024080 (.leaf 69863633840) (.leaf 70355084800)) (.node 71234523360 (.leaf 70846535760) (.leaf 71337986720))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 69139390320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 72398486160 (.node 72271508400 (.node 71829437680 (.node 71763597360 (.leaf 71700108480) .empty) (.leaf 72088096080)) (.node 72320888640 (.leaf 72282089880) (.leaf 72340288020))) (.node 73130119920 (.node 72779419440 (.leaf 72476083680) (.leaf 72812339600)) (.node 73329656400 (.leaf 73287330480) (.leaf 73378665360))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 75036801840 (.node 74296640880 (.node 73795241520 (.node 73628961120 (.leaf 73562448960) .empty) (.leaf 74045941200)) (.node 74778143440 (.leaf 74547340560) (.leaf 74798040240))) (.node 75308393160 (.node 75269594400 (.leaf 75048739920) (.leaf 75299439600)) (.node 75366591300 (.leaf 75347191920) (.leaf 75424789440))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 73462680720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 71500572000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 77386898160 (.node 76278362160 (.node 75761045360 (.node 75757350240 (.leaf 75602807280) .empty) (.leaf 75890374560)) (.node 76743947280 (.leaf 76506590160) (.leaf 77054337360))) (.node 77553178560 (.node 77410373040 (.leaf 77390593280) (.leaf 77519922480)) (.node 77752715040 (.leaf 77719458960) (.leaf 77885739360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 78451092720 (.node 78314155920 (.node 78295897680 (.node 78218300160 (.leaf 78052019760) .empty) (.leaf 78304065840)) (.node 78373495200 (.leaf 78334696440) (.leaf 78392894580))) (.node 79356397120 (.node 79085981520 (.leaf 78578070480) (.leaf 79227067920)) (.node 79615055520 (.leaf 79593892560) (.leaf 79681567680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 77985507600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 81322200960 (.node 80779018320 (.node 80468628240 (.node 80101803600 (.leaf 80080640640) .empty) (.leaf 80609714640)) (.node 80985945040 (.leaf 80975054160) (.leaf 81244603440))) (.node 81477396000 (.node 81399798480 (.leaf 81360999720) (.leaf 81419197860)) (.node 81710188560 (.leaf 81643676400) (.leaf 81809956800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 84270906720 (.node 83805321600 (.node 82175773680 (.node 81976237200 (.leaf 81968846960) .empty) (.leaf 82951748880)) (.node 83938345920 (.leaf 83934650800) (.leaf 84092888880))) (.node 84503699280 (.node 84387303000 (.leaf 84348504240) (.leaf 84426101760)) (.node 84884632560 (.leaf 84658894320) (.leaf 84897655920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 81942981120 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 80003043120 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 75550139280 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 85667662080 (.node 85409003680 (.node 85392543600 (.node 85148355600 (.leaf 84996671760) .empty) (.leaf 85399055280)) (.node 85567893840 (.leaf 85434869520) (.leaf 85649754960))) (.node 86151154320 (.node 86066735040 (.node 85900454640 (.leaf 85734174240) .empty) (.leaf 86133247200)) (.node 86366039760 (.leaf 86233015440) (.leaf 86391905600))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 87374807520 (.node 86916276720 (.node 86804237520 (.node 86652553680 (.leaf 86408365680) .empty) (.leaf 86883356560)) (.node 87297210000 (.leaf 87142014960) (.leaf 87355408140))) (.node 87862563360 (.node 87452405040 (.leaf 87413606280) (.leaf 87530002560)) (.node 87995587680 (.leaf 87866258480) (.leaf 88195124160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 86401854000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 90323513280 (.node 89857928160 (.node 89824672080 (.node 89625135600 (.leaf 88849160400) .empty) (.leaf 89832062320)) (.node 90090720720 (.leaf 89990952480) (.leaf 90157232880))) (.node 90478708320 (.node 90401110800 (.leaf 90381711420) (.leaf 90439909560)) (.node 90556305840 (.leaf 90489793680) (.leaf 90814964240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 93272219040 (.node 92207016720 (.node 92119341600 (.node 91797866160 (.leaf 91699105680) .empty) (.leaf 92185853760)) (.node 92714927760 (.leaf 92582970480) (.leaf 93222838800))) (.node 93466212840 (.node 93408014700 (.leaf 93349816560) (.leaf 93427414080)) (.node 93496843440 (.leaf 93486753360) (.leaf 93582609120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 91332281040 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 88571442960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 94414011120 (.node 94247730720 (.node 94048194240 (.node 93815401680 (.leaf 93748889520) .empty) (.leaf 94081450320)) (.node 94390536240 (.leaf 94280986800) (.leaf 94410316000))) (.node 95212157040 (.node 94746571920 (.leaf 94513779360) (.leaf 95056962000)) (.node 95393217920 (.leaf 95294319120) (.leaf 95522547120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 96501469680 (.node 96376119840 (.node 96167831760 (.node 96043559040 (.leaf 96000070320) .empty) (.leaf 96250770000)) (.node 96453717360 (.leaf 96434317980) (.leaf 96492516120))) (.node 97002869040 (.node 96752169360 (.leaf 96531314880) (.leaf 96764107440)) (.node 97253568720 (.leaf 97022765840) (.leaf 97504268400))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 95910534720 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 98988569680 (.node 98471252880 (.node 98238460320 (.node 98171948160 (.leaf 98005667760) .empty) (.leaf 98338228560)) (.node 98513578800 (.leaf 98504508960) (.leaf 98670789360))) (.node 99460621260 (.node 99324825600 (.leaf 99021489840) (.leaf 99402423120)) (.node 99518819400 (.leaf 99480020640) (.leaf 99529400880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 101445824480 (.node 100566385920 (.node 100100800800 (.node 100037311920 (.leaf 99971471600) .empty) (.leaf 100300337280)) (.node 101073052080 (.leaf 100954373520) (.leaf 101093232240))) (.node 102262446000 (.node 101976834960 (.leaf 101937275440) (.leaf 102195933840)) (.node 102351128880 (.leaf 102312330120) (.leaf 102428726400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 99712813200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 97754968080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 93730749840 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 84917552720 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 66268282080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 71 33389104320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (71 * (maximumGapScale / 10) : ℕ) 89824672080 =
      [0, 3658168800, 4655851200, 5986094400, 14765699520, 17758746720, 20685281760, 37978443360, 42900343200, 42966855360, 46891072800, 46891072800, 80280177120, 97905899520, 99901264320, 100233825120, 104823164160, 107749699200, 120520033920, 121517716320, 129698712000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 71 89824672080 = 33389104320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 71 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 71 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 71 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 71 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 71 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 71 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 71 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 71 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 71 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 71 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 71 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 71 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 71 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 71 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 71 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 71 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 71 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 71 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 71 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 71 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 71 20 phases = true := by
  decide +kernel

theorem exactSample_62_71 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((33389104320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 71 (by decide) 33389104320 89824672080 phases ?_ phasesBound witnessGap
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
