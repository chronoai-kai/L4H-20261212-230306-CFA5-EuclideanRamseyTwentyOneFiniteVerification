import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 864658080 (.node 465585120 (.node 387987600 (.node 232792560 (.leaf 25865840) .empty) (.leaf 432329040)) (.node 698377680 (.leaf 581981400) (.leaf 750109360))) (.node 1629547920 (.node 1474352880 (.leaf 1430011440) (.leaf 1571349780)) (.node 2010481200 (.leaf 1739097360) (.leaf 2095133040))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3142699560 (.node 2814673680 (.node 2754711960 (.node 2560718160 (.leaf 2427693840) .empty) (.leaf 2793510720)) (.node 2948705760 (.leaf 2909907000) (.leaf 3026303280))) (.node 3990729600 (.node 3618866160 (.leaf 3558400560) (.leaf 3957473520)) (.node 4132067940 (.leaf 4112668560) (.leaf 4267863600))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2357024670 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5587021440 (.node 5315430120 (.node 5121436320 (.node 4986661680 (.leaf 4970805840) .empty) (.leaf 5147302160)) (.node 5509423920 (.leaf 5354228880) (.leaf 5553765360))) (.node 6233667440 (.node 5819814000 (.leaf 5703417720) (.leaf 5871545680)) (.node 6407921520 (.leaf 6327725040) (.leaf 6551447760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7549130160 (.node 7116801120 (.node 6750984240 (.leaf 6692786100) (.leaf 6860533680)) (.node 7216569360 (.leaf 7131917520) (.leaf 7320032720))) (.node 7936110000 (.node 7876148280 (.leaf 7682154480) (.leaf 7914947040)) (.node 8147739600 (.leaf 8070142080) (.leaf 8264135880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6595789200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4423058640 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10242872640 (.node 9234104880 (.node 9078909840 (.node 8794385600 (.leaf 8750261520) .empty) (.leaf 9112165920)) (.node 9544494960 (.leaf 9253504260) (.leaf 9677519280))) (.node 10630860240 (.node 10436866440 (.leaf 10268738480) (.leaf 10475665200)) (.node 10644968880 (.leaf 10639989360) (.leaf 10675201680))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12238237440 (.node 11672884080 (.node 11355103760 (.leaf 11028547530) (.leaf 11449161360)) (.node 11814222420 (.leaf 11717225520) (.leaf 11872420560))) (.node 12670566480 (.node 12338005680 (.leaf 12253353840) (.leaf 12441469040)) (.node 12950617680 (.leaf 12803590800) (.leaf 12997584600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10992982000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14371877520 (.node 13801273200 (.node 13589265690 (.node 13191578400 (.leaf 13057546320) .empty) (.leaf 13734761040)) (.node 14200346160 (.leaf 13871697840) (.leaf 14355541200))) (.node 15364308960 (.node 14640065440 (.leaf 14374940580) (.leaf 14798955600)) (.node 15597101520 (.leaf 15558302760) (.leaf 15752296560))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16838661840 (.node 16149983850 (.node 15796638000 (.leaf 15766405200) (.leaf 16114418320)) (.node 16570597680 (.leaf 16528271760) (.leaf 16683466800))) (.node 17200783600 (.node 16935658740 (.leaf 16927344720) (.leaf 16993856880)) (.node 17374790160 (.leaf 17359673760) (.leaf 17459442000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15761425680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13036383360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8679836880 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18856197360 (.node 18157819680 (.node 18041423400 (.node 17925027120 (.leaf 17651153520) .empty) (.leaf 18119020920)) (.node 18313014720 (.leaf 18287148880) (.leaf 18710702010))) (.node 19496376900 (.node 19011392400 (.leaf 18922709520) (.leaf 19321782480)) (.node 19761501760 (.leaf 19540881360) (.leaf 19920391920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21692034000 (.node 20914573680 (.node 20718537840 (.node 20679739080 (.leaf 20485745280) .empty) (.leaf 20887841520)) (.node 21271420170 (.leaf 20918074320) (.leaf 21649708080))) (.node 22057095060 (.node 21960098160 (.leaf 21804903120) (.leaf 22048781040)) (.node 22335833520 (.leaf 22115293200) (.leaf 22481110080))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20083649040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 24288023760 (.node 23408585200 (.node 23240457240 (.node 23046463440 (.leaf 22772589840) .empty) (.leaf 23279256000)) (.node 24044145840 (.leaf 23977633680) (.leaf 24132828720))) (.node 25174852560 (.node 24443218800 (.leaf 24400892880) (.leaf 24662317680)) (.node 25374389040 (.leaf 25205085360) (.leaf 25607181600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 52770397680 (.node 52203731580 (.node 51912740880 (.leaf 51418056690) (.leaf 52067935920)) (.node 52378326000 (.leaf 52345069920) (.leaf 52716933360))) (.node 53309496240 (.node 53193099960 (.leaf 52910423280) (.leaf 53254721520)) (.node 53521125840 (.leaf 53387093760) (.leaf 53542288800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 51364993680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22684341680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 54905788080 (.node 54551056560 (.node 54191657520 (.node 53978774850 (.leaf 53908105680) .empty) (.leaf 54325318320)) (.node 54764449740 (.leaf 54706251600) (.leaf 54861446640))) (.node 55637421840 (.node 55471141440 (.leaf 55144449360) (.leaf 55585690160)) (.node 55870214400 (.leaf 55753818120) (.leaf 55903470480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 57838369680 (.node 57034177200 (.node 56539493010 (.leaf 56309933680) (.leaf 56672055440)) (.node 57325167900 (.leaf 57189372240) (.leaf 57758420720))) (.node 58314536280 (.node 58120542480 (.leaf 58031859600) (.leaf 58198140000)) (.node 58430932560 (.leaf 58376157840) (.leaf 58508530080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 55947811920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 59982882960 (.node 59362102800 (.node 59100211170 (.node 59029542000 (.leaf 58896517680) .empty) (.leaf 59232773600)) (.node 59827687920 (.leaf 59672492880) (.leaf 59885886060))) (.node 60592577760 (.node 60265885680 (.leaf 60160248720) (.leaf 60293273040)) (.node 60707126480 (.leaf 60681260640) (.leaf 60734353680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 62155613520 (.node 61157931120 (.node 60991650720 (.leaf 60875254440) (.leaf 61069248240)) (.node 61431370000 (.leaf 61351421040) (.leaf 61793491760))) (.node 63241978800 (.node 62959806000 (.leaf 62879857040) (.leaf 63153295920)) (.node 63435972600 (.leaf 63319576320) (.leaf 63552368880))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 60758858160 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 58642562160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 53775081360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17562905360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 65078453440 (.node 64483539120 (.node 64045341360 (.node 64017954000 (.leaf 63718649280) .empty) (.leaf 64150978320)) (.node 64793929200 (.leaf 64638734160) (.leaf 64949124240))) (.node 65714014080 (.node 65414709360 (.leaf 65281685040) (.leaf 65668664880)) (.node 65880294480 (.leaf 65802696960) (.leaf 65996690760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 67771734030 (.node 66986059140 (.node 66472857360 (.node 66279367440 (.leaf 66190684560) .empty) (.leaf 66552806320)) (.node 67277049840 (.leaf 67121854800) (.leaf 67639171600))) (.node 68407756560 (.node 68081242320 (.leaf 68001293360) (.leaf 68363415120)) (.node 68557408920 (.leaf 68441012640) (.leaf 68673805200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 66113087040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 69760170480 (.node 69272414640 (.node 68840085600 (.node 68751402720 (.leaf 68725536880) .empty) (.leaf 69166777680)) (.node 69546777300 (.leaf 69449780400) (.leaf 69604975440))) (.node 70403121360 (.node 70199889760 (.leaf 70119569520) (.leaf 70332452190)) (.node 70790101200 (.leaf 70536145680) (.leaf 70924133280))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 72243291120 (.node 71594293680 (.node 71118127080 (.leaf 71056505520) (.leaf 71400803760)) (.node 71966157120 (.leaf 71932901040) (.leaf 72107495460))) (.node 73122729680 (.node 72893170350 (.leaf 72398486160) (.leaf 72946233360)) (.node 73484851440 (.leaf 73329656400) (.leaf 73529192880))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 71001730800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 68698309680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 74881606800 (.node 74526875280 (.node 73846973200 (.node 73795241520 (.leaf 73678845240) .empty) (.leaf 73961521920)) (.node 74668213620 (.leaf 74571216720) (.leaf 74726411760))) (.node 75657582000 (.node 75453888510 (.leaf 75107345040) (.leaf 75524557680)) (.node 75911537520 (.leaf 75890374560) (.leaf 76045569600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 77209532400 (.node 76662265680 (.node 76239563400 (.leaf 76177941840) (.leaf 76522240080)) (.node 77054337360 (.leaf 76715730000) (.leaf 77087593440))) (.node 78014606670 (.node 77364727440 (.leaf 77228931780) (.leaf 77519922480)) (.node 78083525520 (.leaf 78067669680) (.leaf 78218300160))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 76123167120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 78968409520 (.node 78650629200 (.node 78567489000 (.node 78451092720 (.leaf 78412293960) .empty) (.leaf 78606287760)) (.node 78800281560 (.leaf 78683885280) (.leaf 78916677840))) (.node 79789649940 (.node 79648311600 (.leaf 79424588880) (.leaf 79692653040)) (.node 79957397520 (.leaf 79847848080) (.leaf 80228781360))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 81360999720 (.node 81011810880 (.node 80779018320 (.leaf 80645994000) (.leaf 80973012120)) (.node 81167005920 (.leaf 81032973840) (.leaf 81244603440))) (.node 81891249440 (.node 81837166320 (.leaf 81776700720) (.leaf 81847125360)) (.node 82209029760 (.leaf 82175773680) (.leaf 82330968720))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 80313433200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 78244166000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 73562448960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 83805321600 (.node 83533730280 (.node 83339736480 (.node 82774383120 (.leaf 82641358800) .empty) (.leaf 83365602320)) (.node 83727724080 (.leaf 83572529040) (.leaf 83772065520))) (.node 84451967600 (.node 84038114160 (.leaf 83921717880) (.leaf 84089845840)) (.node 84626221680 (.leaf 84546025200) (.leaf 84769747920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 85767430320 (.node 85335101280 (.node 84969284400 (.leaf 84911086260) (.leaf 85078833840)) (.node 85434869520 (.leaf 85350217680) (.leaf 85538332880))) (.node 86133247200 (.node 86047481520 (.leaf 85900454640) (.leaf 86094448440)) (.node 86288442240 (.leaf 86154410160) (.leaf 86686129530))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 84814089360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 88461172800 (.node 87452405040 (.node 87297210000 (.node 87012685760 (.leaf 86968561680) .empty) (.leaf 87330466080)) (.node 87762795120 (.leaf 87471804420) (.leaf 87895819440))) (.node 88858289520 (.node 88693965360 (.leaf 88655166600) (.leaf 88849160400)) (.node 88893501840 (.leaf 88863269040) (.leaf 89211282160))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 90456537600 (.node 90024208560 (.node 89667461520 (.leaf 89625135600) (.leaf 89935525680)) (.node 90090720720 (.leaf 90032522580) (.leaf 90297647440))) (.node 90748017360 (.node 90556305840 (.leaf 90471654000) (.leaf 90659769200)) (.node 91021890960 (.leaf 90888866640) (.leaf 91215884760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 89246847690 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 86898137040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 92593240740 (.node 92019573360 (.node 91807565850 (.node 91409878560 (.leaf 91384012720) .empty) (.leaf 91953061200)) (.node 92418646320 (.leaf 92108256240) (.leaf 92590177680))) (.node 93582609120 (.node 93017255760 (.leaf 92858365600) (.leaf 93180512880)) (.node 93776602920 (.leaf 93699005400) (.leaf 93815401680))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 94788897840 (.node 94014938160 (.node 93984705360 (.leaf 93979725840) (.leaf 94011437520)) (.node 94368284010 (.leaf 94332718480) (.leaf 94746571920))) (.node 95153958900 (.node 95056962000 (.leaf 94901766960) (.leaf 95145644880)) (.node 95419083760 (.leaf 95212157040) (.leaf 95577973920))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 93970596720 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 97074497520 (.node 96337321080 (.node 95869453680 (.node 95781205520 (.leaf 95677742160) .empty) (.leaf 96143327280)) (.node 96505449040 (.leaf 96376119840) (.leaf 96929002170))) (.node 97540082640 (.node 97229692560 (.leaf 97141009680) (.leaf 97384887600)) (.node 97759181520 (.leaf 97714677060) (.leaf 98138692080))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 99910334160 (.node 99106141680 (.node 98898039240 (.leaf 98704045440) (.leaf 98936838000)) (.node 99648909360 (.leaf 99136374480) (.leaf 99868008240))) (.node 100333593360 (.node 100178398320 (.leaf 100023203280) (.leaf 100267081200)) (.node 100902641840 (.leaf 100554133680) (.leaf 101264763600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 98301949200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 95593090320 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 91254683520 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 82350368100 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 63629966400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 157 34453298880) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (157 * (maximumGapScale / 10) : ℕ) 93815401680 =
      [0, 3724680960, 18157819680, 20951330400, 37246809600, 53542288800, 87995587680, 87995587680, 88461172800, 97772875200, 99169630560, 99169630560, 117793035360, 120120960960, 124776812160, 129432663360, 130363833600, 144331387200, 146193727680, 148056068160, 148987238400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 157 93815401680 = 34453298880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 157 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 157 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 157 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 157 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 157 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 157 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 157 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 157 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 157 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 157 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 157 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 157 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 157 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 157 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 157 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 157 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 157 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 157 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 157 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 157 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 157 20 phases = true := by
  decide +kernel

theorem exactSample_65_157 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((157 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 157 (by decide) 34453298880 93815401680 phases ?_ phasesBound witnessGap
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
