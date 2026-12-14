import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 534053520 (.node 266048640 (.node 129329200 (.node 77597520 (.leaf 17907120) .empty) (.leaf 232792560)) (.node 399072960 (.leaf 332560800) (.leaf 465585120))) (.node 1396755360 (.node 877448880 (.node 801841040 (.leaf 698377680) .empty) (.leaf 952333200)) (.node 1587222000 (.leaf 1474352880) (.leaf 1687746060))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2959791120 (.node 2596532400 (.node 2286844560 (.node 2095133040 (.leaf 2017535520) .empty) (.leaf 2327925600)) (.node 2826766800 (.leaf 2693742480) (.leaf 2909907000))) (.node 3569485920 (.node 3259095840 (.leaf 3092815440) (.leaf 3336693360)) (.node 3830495760 (.leaf 3802278480) (.leaf 3905741840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1736990640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5453997120 (.node 4914509600 (.node 4521076560 (.node 4465384560 (.leaf 4132067940) .empty) (.leaf 4578253680)) (.node 5354228880 (.leaf 5250765520) (.leaf 5387484960))) (.node 5819814000 (.node 5587021440 (.leaf 5520509280) (.leaf 5655489840)) (.node 5998885200 (.leaf 5923277360) (.leaf 6073769520))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 6996029040 (.node 6809182380 (.node 6708658320 (.leaf 6595789200) .empty) (.leaf 6858426960)) (.node 7216569360 (.leaf 7138971840) (.leaf 7408280880))) (.node 8031343320 (.node 7811483680 (.leaf 7717968720) (.leaf 7948203120)) (.node 8214251760 (.leaf 8081227440) (.leaf 8264135880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6518191680 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3957473520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9586820880 (.node 9024135120 (.node 8923714800 (.node 8690922240 (.leaf 8577510480) .empty) (.leaf 8951932080)) (.node 9078909840 (.leaf 9027178160) (.leaf 9156507360))) (.node 10475665200 (.node 10035945920 (.node 9777287520 (.leaf 9699690000) .empty) (.leaf 10372201840)) (.node 10641945600 (.leaf 10575433440) (.leaf 10708457760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11979863280 (.node 11639628000 (.node 11120321520 (.node 11044713680 (.leaf 10941250320) .empty) (.leaf 11195205840)) (.node 11830094640 (.leaf 11717225520) (.leaf 11930618700))) (.node 12493200720 (.node 12260408160 (.leaf 12117465360) (.leaf 12338005680)) (.node 12839405040 (.leaf 12570798240) (.leaf 12932920000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10776926160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14045151120 (.node 13385572200 (.node 13202663760 (.node 13152779640 (.leaf 13069639440) .empty) (.leaf 13335688080)) (.node 13698946800 (.leaf 13579566000) (.leaf 13734761040))) (.node 14277943680 (.node 14145571440 (.leaf 14073368400) (.leaf 14200346160)) (.node 14708257200 (.leaf 14592417840) (.leaf 14821126320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16166150000 (.node 15829894080 (.node 15696869760 (.node 15597101520 (.leaf 15493638160) .empty) (.leaf 15763381920)) (.node 15898362480 (.leaf 15896406240) (.leaf 16062686640))) (.node 17052055020 (.node 16838661840 (.leaf 16761064320) (.leaf 16951530960)) (.node 17381844480 (.leaf 17101299600) (.leaf 17459442000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14898723840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12958785840 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8458129680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18324100080 (.node 18054356320 (.node 17692234560 (.node 17614637040 (.leaf 17586419760) .empty) (.leaf 17960841360)) (.node 18191075760 (.leaf 18080222160) (.leaf 18274215960))) (.node 18820383120 (.node 18590148720 (.node 18507008520 (.leaf 18457124400) .empty) (.leaf 18701002320)) (.node 19194804720 (.leaf 19166587440) (.leaf 19267007760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20718537840 (.node 19829693520 (.node 19713854160 (.node 19679924880 (.leaf 19399380000) .empty) (.leaf 19729169460)) (.node 20020160160 (.leaf 19942562640) (.leaf 20615074480))) (.node 42445843440 (.node 20951330400 (.leaf 20884818240) (.leaf 42109587520)) (.node 42601038480 (.leaf 42503020560) (.leaf 42892029180))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19321782480 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 44064306000 (.node 43454611200 (.node 43193601360 (.node 43118355280 (.leaf 43066623600) .empty) (.leaf 43221818640)) (.node 43828490160 (.leaf 43765001280) (.leaf 43931281680))) (.node 44346982680 (.node 44197330320 (.leaf 44114190120) (.leaf 44330354640)) (.node 44463378960 (.leaf 44427564720) (.leaf 44696171520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 46325719440 (.node 45436875120 (.node 45006561600 (.node 44977973040 (.leaf 44928964080) .empty) (.leaf 45287106480)) (.node 46071763920 (.leaf 45627341760) (.leaf 46146648240))) (.node 46758048480 (.node 46625024160 (.leaf 46558512000) (.leaf 46691536320)) (.node 46824560640 (.leaf 46791304560) (.leaf 46894767920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 44737252560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 42984461520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 48315037680 (.node 48013465500 (.node 47567279760 (.node 47024097120 (.leaf 47006190000) .empty) (.leaf 47903535680)) (.node 48188059920 (.leaf 48105897840) (.leaf 48239791600))) (.node 48912303440 (.node 48576047520 (.leaf 48343254960) (.leaf 48886437600)) (.node 49185742320 (.leaf 48949926480) (.leaf 49235626440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 50558311440 (.node 49858688880 (.node 49584815280 (.node 49468419000 (.leaf 49451790960) .empty) (.leaf 49817607840)) (.node 50127997920 (.leaf 50099409360) (.leaf 50408542800))) (.node 51447155760 (.node 51193200240 (.leaf 50748778080) (.leaf 51268084560)) (.node 51679948320 (.leaf 51474543120) (.leaf 51812972640))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 49318766640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 52987168080 (.node 52127626320 (.node 52016204240 (.node 51945996960 (.leaf 51912740880) .empty) (.leaf 52067935920)) (.node 52574361840 (.leaf 52145533440) (.leaf 52688716080))) (.node 53227334160 (.node 53076703680 (.leaf 53024972000) (.leaf 53134901820)) (.node 53361227920 (.leaf 53309496240) (.leaf 53436474000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 54589855320 (.node 54307178640 (.node 54033739760 (.node 54007873920 (.leaf 53697483840) .empty) (.leaf 54071362800)) (.node 54440202960 (.leaf 54357062760) (.leaf 54573227280))) (.node 55529979120 (.node 54939044160 (.leaf 54706251600) (.leaf 55249434240)) (.node 55870214400 (.leaf 55812016260) (.leaf 55921946080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 53464691280 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 51879484800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 46946499600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17514216720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 57067433280 (.node 56934408960 (.node 56595979440 (.node 56568592080 (.leaf 56389520880) .empty) (.leaf 56801384640)) (.node 57000921120 (.leaf 56949525360) (.leaf 57034177200))) (.node 57266969760 (.node 57189372240 (.node 57137640560 (.leaf 57133945440) .empty) (.leaf 57249062640)) (.node 57810152400 (.leaf 57695798160) (.leaf 58108604400))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 59155176080 (.node 58482664240 (.node 58348770480 (.node 58256338140 (.leaf 58198140000) .empty) (.leaf 58430932560)) (.node 58818920160 (.leaf 58557910320) (.leaf 59129310240))) (.node 59561639280 (.node 59428614960 (.leaf 59192799120) (.leaf 59478499080)) (.node 59711291640 (.leaf 59694663600) (.leaf 59827687920))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 58146408320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 61436072880 (.node 60933452580 (.node 60370870560 (.node 60170750640 (.leaf 60060480480) .empty) (.leaf 60603663120)) (.node 61043382400 (.leaf 60991650720) (.leaf 61069248240))) (.node 61922820960 (.node 61690028400 (.leaf 61510957200) (.leaf 61717415760)) (.node 62122357440 (.leaf 62070961680) (.leaf 62155613520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 63604100560 (.node 62931588720 (.node 62370498960 (.node 62310808560 (.leaf 62255381760) .empty) (.leaf 62388406080)) (.node 63319576320 (.leaf 63230040720) (.leaf 63552368880))) (.node 64250746560 (.node 63940356480 (.leaf 63679346640) (.leaf 64089582480)) (.node 64314235440 (.leaf 64276612400) (.leaf 64550051280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 62188869600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 59964624720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 65725099440 (.node 65086061040 (.node 64832727960 (.node 64816099920 (.leaf 64683075600) .empty) (.leaf 64949124240)) (.node 65292186960 (.leaf 65181916800) (.leaf 65492306880))) (.node 66557509200 (.node 66164818720 (.leaf 66054888900) (.leaf 66190684560)) (.node 66811464720 (.leaf 66632393520) (.leaf 66838852080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 67509842400 (.node 67376818080 (.node 67277049840 (.node 67243793760 (.leaf 67192398000) .empty) (.leaf 67310305920)) (.node 67443330240 (.leaf 67432244880) (.leaf 67491935280))) (.node 68441012640 (.node 68053025040 (.leaf 67767139440) (.leaf 68351477040)) (.node 68673805200 (.leaf 68454706320) (.leaf 68725536880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 67044257280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 70070560560 (.node 69721371720 (.node 69398048720 (.node 69372182880 (.leaf 69211018800) .empty) (.leaf 69435671760)) (.node 69937536240 (.leaf 69804511920) (.leaf 69954164280))) (.node 70691340720 (.node 70303353120 (.leaf 70207497360) (.leaf 70613743200)) (.node 71176325220 (.leaf 70846535760) (.leaf 71312120880))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 72613371600 (.node 72398486160 (.node 71958766880 (.node 71932901040 (.leaf 71678945520) .empty) (.leaf 72313834320)) (.node 72498254400 (.leaf 72431742240) (.leaf 72564766560))) (.node 73472913360 (.node 72888575760 (.leaf 72631278720) (.leaf 73174461360)) (.node 73576142640 (.leaf 73562448960) (.leaf 73795241520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 71467315920 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 69061792800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 64599935400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 75075600600 (.node 74519485040 (.node 74332455120 (.node 74183229120 (.leaf 73853439660) .empty) (.leaf 74493619200)) (.node 74925948240 (.leaf 74557108080) (.leaf 75058972560))) (.node 75735179520 (.node 75363528240 (.node 75328933680 (.leaf 75191996880) .empty) (.leaf 75424789440)) (.node 75967972080 (.leaf 75812777040) (.leaf 76297761540))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 77686202880 (.node 77435270640 (.node 77054337360 (.node 76944787920 (.leaf 76800381840) .empty) (.leaf 77080203200)) (.node 77553178560 (.leaf 77519922480) (.leaf 77619690720))) (.node 78594349680 (.node 77752715040 (.leaf 77734807920) (.leaf 78295897680)) (.node 78697578960 (.leaf 78683885280) (.leaf 78968409520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 76433557200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 80197036920 (.node 79678544400 (.node 79615055520 (.node 79453891440 (.leaf 79304665440) .empty) (.leaf 79640921360)) (.node 80047384560 (.leaf 79977177280) (.leaf 80180408880))) (.node 80484964560 (.node 80429829480 (.leaf 80313433200) (.leaf 80446457520)) (.node 80934213360 (.leaf 80856615840) (.leaf 80985945040))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 82741127040 (.node 82175773680 (.node 81942981120 (.node 81554993520 (.leaf 81322200960) .empty) (.leaf 82066224240)) (.node 82556706960 (.leaf 82201639520) (.leaf 82641358800))) (.node 83191595760 (.node 82874151360 (.leaf 82807639200) (.leaf 82959917040)) (.node 83572529040 (.leaf 83417334000) (.leaf 83715786000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 81089408400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 78974875980 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 84799980720 (.node 84575327760 (.node 84096312300 (.node 84089845840 (.leaf 83819015280) .empty) (.leaf 84426101760)) (.node 84736491840 (.leaf 84658894320) (.leaf 84762357680))) (.node 85318473240 (.node 85168820880 (.leaf 85098613600) (.leaf 85301845200)) (.node 85551265800 (.leaf 85434869520) (.leaf 85567893840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 87297210000 (.node 86443637280 (.node 86210844720 (.node 86107381360 (.leaf 86055649680) .empty) (.leaf 86294411280)) (.node 87064417440 (.leaf 86676429840) (.leaf 87187660560))) (.node 87929075520 (.node 87762795120 (.leaf 87678143280) (.leaf 87862563360)) (.node 88062099840 (.leaf 87995587680) (.leaf 88081353360))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 85900454640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 89696764080 (.node 88926757920 (.node 88693965360 (.node 88538770320 (.leaf 88313032080) .empty) (.leaf 88837222320)) (.node 89217748620 (.leaf 89211282160) (.leaf 89547538080))) (.node 89921417040 (.node 89857928160 (.leaf 89780330640) (.leaf 89883794000)) (.node 90220049920 (.leaf 89935525680) (.leaf 90423281520))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 91894863060 (.node 91228817680 (.node 90689330160 (.node 90672702120 (.leaf 90556305840) .empty) (.leaf 91177086000)) (.node 91415847600 (.leaf 91332281040) (.leaf 91565073600))) (.node 92799579600 (.node 92309096880 (.leaf 92185853760) (.leaf 92418646320)) (.node 93050511840 (.leaf 92884231440) (.leaf 93117024000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 90439909560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 88228380240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 83805321600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 73846973200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 56314636560 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 11 31142471360) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 85098613600 =
      [0, 491450960, 3517754240, 10320470160, 16036820800, 21313452160, 23667243600, 37014017040, 38695296640, 47593145600, 48601913360, 51628216640, 53050837840, 53387093760, 56672055440, 56672055440, 87814526800, 92185853760, 108222674560, 118879400640, 122578215760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 11 85098613600 = 31142471360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 11 20 phases = true := by
  decide +kernel

theorem exactSample_62_11 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((31142471360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 11 (by decide) 31142471360 85098613600 phases ?_ phasesBound witnessGap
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
