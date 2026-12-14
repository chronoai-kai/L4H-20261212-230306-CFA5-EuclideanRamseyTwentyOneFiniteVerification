import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 534053520 (.node 232792560 (.node 38798760 (.leaf 29099070) .empty) (.leaf 491450960)) (.node 1008767760 (.leaf 931170240) (.leaf 1097450640))) (.node 1629547920 (.node 1458016560 (.leaf 1370889520) (.leaf 1563035760)) (.node 1810608800 (.leaf 1804142340) (.leaf 1823541720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2779817040 (.node 2361181680 (.node 2250328080 (.leaf 2194901280) (.leaf 2327925600)) (.node 2706213510 (.leaf 2677114440) (.leaf 2715913200))) (.node 3458632320 (.node 3129766640 (.leaf 2826766800) (.leaf 3292351920)) (.node 3569485920 (.leaf 3491888400) (.leaf 3608284680))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2095133040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4940375440 (.node 4500656160 (.node 4474790320 (.node 4423058640 (.leaf 4090497840) .empty) (.leaf 4481256780)) (.node 4655851200 (.leaf 4556082960) (.leaf 4722363360))) (.node 5390043120 (.node 5158193040 (.leaf 5025580560) (.leaf 5354228880)) (.node 5533300080 (.leaf 5461671600) (.leaf 5604928560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6699252560 (.node 6246600360 (.node 5819814000 (.leaf 5748185520) (.leaf 5891442480)) (.node 6259533280 (.leaf 6256300050) (.leaf 6285399120))) (.node 7138971840 (.node 7061374320 (.leaf 6983776800) (.leaf 7083545040)) (.node 7216569360 (.leaf 7158371220) (.leaf 7271344080))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5676557040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3957473520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8458129680 (.node 8196748560 (.node 8065577520 (.node 8031343320 (.leaf 7682154480) .empty) (.leaf 8147739600)) (.node 8347276080 (.leaf 8302934640) (.leaf 8380532160))) (.node 9544494960 (.node 8923714800 (.leaf 8904315420) (.leaf 9389299920)) (.node 9806386590 (.leaf 9611007120) (.leaf 9816086280))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11148177040 (.node 10708457760 (.node 10268738480 (.leaf 10076592240) (.leaf 10311341040)) (.node 10874738160 (.leaf 10786055280) (.leaf 11057646600))) (.node 11587896320 (.node 11406835440 (.leaf 11340323280) (.leaf 11581429860)) (.node 11872420560 (.leaf 11600829240) (.leaf 11896925040))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10010080080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13235919840 (.node 12557104560 (.node 12483501030 (.node 12454401960 (.leaf 12027615600) .empty) (.leaf 12493200720)) (.node 12907054160 (.leaf 12604054320) (.leaf 13069639440))) (.node 13385572200 (.node 13346773440 (.leaf 13269175920) (.leaf 13372639280)) (.node 13867785360 (.leaf 13734761040) (.leaf 14258544300))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15238959120 (.node 14717662960 (.node 14355541200 (.leaf 14333370480) (.leaf 14433138720)) (.node 14935480560 (.leaf 14802868080) (.leaf 15131516400))) (.node 15525473040 (.node 15382216080 (.leaf 15310587600) (.leaf 15453844560)) (.node 15668730000 (.leaf 15597101520) (.leaf 15740358480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14277943680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11972188800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7578691120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16935658740 (.node 16761064320 (.node 16062686640 (.node 16036820800 (.leaf 16033587570) .empty) (.leaf 16476540080)) (.node 16860832560 (.leaf 16838661840) (.leaf 16916259360))) (.node 17808630840 (.node 17355978640 (.leaf 16993856880) (.leaf 17459442000)) (.node 17925027120 (.leaf 17842865040) (.leaf 18080222160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19321782480 (.node 18701002320 (.node 18235417200 (.leaf 18157819680) (.leaf 18635657040)) (.node 19166587440 (.leaf 18710702010) (.leaf 19222014240))) (.node 19787367600 (.node 19593373800 (.leaf 19388294640) (.leaf 19612773180)) (.node 20046026000 (.leaf 19853879760) (.leaf 20088628560))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18124563600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21649708080 (.node 21184122960 (.node 20925464560 (.node 20652025680 (.leaf 20563342800) .empty) (.leaf 21117610800)) (.node 21378116760 (.leaf 21358717380) (.leaf 21583195920))) (.node 22260788550 (.node 21749476320 (.leaf 21674212560) (.leaf 21804903120)) (.node 22334392080 (.leaf 22270488240) (.leaf 22381341840))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23861237400 (.node 23128625520 (.node 23013207360 (.leaf 22891268400) (.leaf 23046463440)) (.node 23162859720 (.leaf 23149926800) (.leaf 23512048560))) (.node 24132828720 (.node 24055231200 (.leaf 24035831820) (.leaf 24110658000)) (.node 24494950480 (.leaf 24210426240) (.leaf 24908803920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22846926960 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20485745280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25814108320 (.node 25446017520 (.node 25302760560 (.node 25231132080 (.leaf 25159503600) .empty) (.leaf 25374389040)) (.node 25589274480 (.leaf 25517646000) (.leaf 25810875090))) (.node 26615949360 (.node 26253827600 (.leaf 25839974160) (.leaf 26538351840)) (.node 26693546880 (.leaf 26638120080) (.leaf 26712946260))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27901851120 (.node 27598851280 (.node 27236729520 (.leaf 27133266160) (.leaf 27585918360)) (.node 27702314640 (.leaf 27620152560) (.leaf 27857509680))) (.node 28412944560 (.node 28012704720 (.leaf 27935107200) (.leaf 28367436240)) (.node 28487989530 (.leaf 28478289840) (.leaf 28943874960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26771144400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29865916080 (.node 29390060700 (.node 29165582160 (.leaf 29099070000) (.leaf 29370661320)) (.node 29631167280 (.leaf 29564655120) (.leaf 29823313520))) (.node 60786245520 (.node 60692346000 (.leaf 30263032800) (.leaf 60758858160)) (.node 61379638320 (.leaf 60914053200) (.leaf 61399037700))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 62724662000 (.node 62106604560 (.node 61956077040 (.leaf 61922820960) (.leaf 62000418480)) (.node 62272009800 (.leaf 62155613520) (.leaf 62621198640))) (.node 63164381280 (.node 63086783760 (.leaf 63032009040) (.leaf 63144981900)) (.node 63241978800 (.leaf 63219808080) (.leaf 63604100560))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 61845223440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28999301760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25087875120 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16023887880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 64913310000 (.node 64626796080 (.node 64483539120 (.node 64056752760 (.leaf 64047053070) .empty) (.leaf 64555167600)) (.node 64770053040 (.leaf 64698424560) (.leaf 64841681520))) (.node 65414709360 (.node 64984938480 (.leaf 64949124240) (.leaf 65277772560)) (.node 65580989760 (.leaf 65569904400) (.leaf 65647501920))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 66695068440 (.node 65841495720 (.node 65822096340 (.leaf 65806781040) (.leaf 65828562800)) (.node 66212855280 (.leaf 65880294480) (.leaf 66345879600))) (.node 66844720800 (.node 66733867200 (.leaf 66724167510) (.leaf 66811464720)) (.node 67476586320 (.leaf 67173586480) (.leaf 67523536080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 65747270160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 68492744320 (.node 68053025040 (.node 67942171440 (.node 67742634960 (.leaf 67626238680) .empty) (.leaf 67975427520)) (.node 68208220080 (.leaf 68108451840) (.leaf 68317769520))) (.node 68740317360 (.node 68518610160 (.leaf 68499210780) (.leaf 68673805200)) (.node 68932463600 (.leaf 68845336560) (.leaf 69139390320))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 70303353120 (.node 70070560560 (.node 69372182880 (.leaf 69294585360) (.leaf 69811902160)) (.node 70274254050 (.leaf 70264554360) (.leaf 70277487280))) (.node 70691340720 (.node 70536145680 (.leaf 70469633520) (.leaf 70563533040)) (.node 71156925840 (.leaf 71001730800) (.leaf 71176325220))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 69205902480 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 67587439920 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 72809296560 (.node 72049297320 (.node 71777706000 (.node 71733364560 (.leaf 71700108480) .empty) (.leaf 71932901040)) (.node 72501949520 (.leaf 72398486160) (.leaf 72545513040))) (.node 72997095600 (.node 72922269420 (.leaf 72864071280) (.leaf 72941668800)) (.node 73795241520 (.leaf 73381388080) (.leaf 73824340590))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 74618969040 (.node 74332455120 (.node 74105631600 (.leaf 74094546240) (.leaf 74260826640)) (.node 74475712080 (.leaf 74404083600) (.leaf 74547340560))) (.node 74833854480 (.node 74726411760 (.leaf 74690597520) (.leaf 74762226000)) (.node 75075600600 (.leaf 75055060080) (.leaf 75191996880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 73834040280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 75849293520 (.node 75599383860 (.node 75524557680 (.node 75424789440 (.leaf 75358277280) .empty) (.leaf 75584068560)) (.node 75618783240 (.leaf 75605850320) (.leaf 75657582000))) (.node 76455727920 (.node 76071435440 (.leaf 75990142800) (.leaf 76123167120)) (.node 76501455030 (.leaf 76472355960) (.leaf 76511154720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 77719458960 (.node 77364727440 (.node 76950874000 (.leaf 76622008320) (.leaf 77253873840)) (.node 77403526200 (.leaf 77390593280) (.leaf 77519922480))) (.node 77985507600 (.node 77830312560 (.leaf 77752715040) (.leaf 77885739360)) (.node 78276498300 (.leaf 78095057040) (.leaf 78295897680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 76588752240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 75347191920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 71622510960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80041841880 (.node 79149470400 (.node 78983190000 (.node 78916677840 (.leaf 78709751120) .empty) (.leaf 79071872880)) (.node 79382262960 (.leaf 79284245040) (.leaf 79847848080))) (.node 80246921040 (.node 80054774800 (.leaf 80051541570) (.leaf 80080640640)) (.node 80340820560 (.leaf 80313433200) (.leaf 80779018320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 82279237040 (.node 81510652080 (.node 81399798480 (.leaf 80953612740) (.leaf 81477396000)) (.node 81826584840 (.leaf 81710188560) (.leaf 82175773680))) (.node 82718956320 (.node 82586584080 (.leaf 82322800560) (.leaf 82641358800)) (.node 82774383120 (.leaf 82728656010) (.leaf 83158675600))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 80934213360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 84181371120 (.node 83805321600 (.node 83611327800 (.node 83572529040 (.leaf 83380817520) .empty) (.leaf 83630727180)) (.node 83882919120 (.leaf 83871833760) (.leaf 84038114160))) (.node 84467885040 (.node 84324628080 (.leaf 84252999600) (.leaf 84396256560)) (.node 84539513520 (.leaf 84503699280) (.leaf 84611142000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 85626581040 (.node 85202076960 (.node 85124479440 (.leaf 84969284400) (.leaf 85135564800)) (.node 85396070760 (.leaf 85376671380) (.leaf 85434869520))) (.node 86022977040 (.node 85848722960 (.leaf 85767430320) (.leaf 85900454640)) (.node 86278742550 (.leaf 86233015440) (.leaf 86288442240))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 84682770480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 83239968240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 87607600080 (.node 87180813720 (.node 87031161360 (.node 86728161520 (.leaf 86399295840) .empty) (.leaf 87167880800)) (.node 87496746480 (.leaf 87297210000) (.leaf 87530002560))) (.node 88053785820 (.node 87872344560 (.leaf 87762795120) (.leaf 87879191400)) (.node 88228380240 (.leaf 88073185200) (.leaf 88487038640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89832062320 (.node 89061532560 (.node 88849160400 (.leaf 88760477520) (.leaf 88926757920)) (.node 89625135600 (.leaf 89159550480) (.leaf 89828829090))) (.node 90118108080 (.node 90024208560 (.leaf 89857928160) (.leaf 90090720720)) (.node 90556305840 (.leaf 90297647440) (.leaf 90711500880))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 88693965360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 91616805280 (.node 91254683520 (.node 91021890960 (.leaf 90912341520) (.leaf 91177086000)) (.node 91487476080 (.leaf 91287939600) (.leaf 91603872360))) (.node 92418646320 (.node 92056524560 (.leaf 91953061200) (.leaf 92385390240)) (.node 92505943530 (.leaf 92496243840) (.leaf 92551670640))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 93649121280 (.node 93349816560 (.node 93017255760 (.leaf 92935963120) (.leaf 93158105040)) (.node 93408014700 (.leaf 93388615320) (.leaf 93582609120))) (.node 94101915600 (.node 93815401680 (.leaf 93660206640) (.leaf 94030287120)) (.node 94245172560 (.leaf 94173544080) (.leaf 94280986800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 92761709040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90730900260 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 86366039760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 78451092720 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 64017954000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 21 30263032800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (21 * (maximumGapScale / 10) : ℕ) 15597101520 =
      [0, 5121436320, 5121436320, 35384469120, 35384469120, 37246809600, 37246809600, 55870214400, 55870214400, 74493619200, 74493619200, 77287129920, 103825481760, 103825481760, 107550162720, 114533939520, 114533939520, 115465109760, 115465109760, 123380056800, 123380056800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 21 15597101520 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 21 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 21 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 21 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 21 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 21 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 21 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 21 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 21 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 21 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 21 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 21 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 21 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 21 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 21 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 21 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 21 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 21 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 21 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 21 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 21 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 21 20 phases = true := by
  decide +kernel

theorem exactSample_55_21 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((21 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 21 (by decide) 30263032800 15597101520 phases ?_ phasesBound witnessGap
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
