import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1015822080 (.node 592562880 (.node 232792560 (.node 155195040 (.leaf 66512160) .empty) (.leaf 290990700)) (.node 737176440 (.leaf 665121600) (.leaf 931170240))) (.node 1551950400 (.node 1484052570 (.node 1396755360 (.leaf 1263731040) .empty) (.leaf 1494773280)) (.node 1629547920 (.leaf 1603682080) (.leaf 1655413760))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2666532960 (.node 2108826720 (.node 1784742960 (.node 1758877120 (.leaf 1707145440) .empty) (.leaf 1928852640)) (.node 2327925600 (.leaf 2228157360) (.leaf 2527462080))) (.node 2865139200 (.node 2793510720 (.leaf 2677114440) (.leaf 2822609790)) (.node 3038555520 (.leaf 2968105140) (.leaf 3089792160))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1681279600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3791193120 (.node 3517754240 (.node 3366538560 (.node 3259095840 (.leaf 3192583680) .empty) (.leaf 3414290880)) (.node 3617238240 (.leaf 3569485920) (.leaf 3669906240))) (.node 4190266080 (.node 3957473520 (.leaf 3879876000) (.leaf 4015671660)) (.node 4317243840 (.leaf 4272428160) (.leaf 4389802560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5483558080 (.node 5354228880 (.node 5276631360 (.node 4740503040 (.leaf 4655851200) .empty) (.leaf 5328363040)) (.node 5405960560 (.leaf 5380094720) (.leaf 5431826400))) (.node 5952838320 (.node 5653533600 (.leaf 5509423920) (.leaf 5833507680)) (.node 6246600360 (.leaf 6052606560) (.leaf 6391213920))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4461857400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3115838880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6917264640 (.node 6763236480 (.node 6589820160 (.node 6547290750 (.leaf 6518191680) .empty) (.leaf 6692786100)) (.node 6828581760 (.leaf 6814473120) (.leaf 6840519840))) (.node 7294166880 (.node 7138971840 (.node 7091219520 (.leaf 6983776800) .empty) (.leaf 7242435200)) (.node 7515874080 (.leaf 7341919200) (.leaf 7604556960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8307018720 (.node 8031343320 (.node 7914947040 (.node 7798550760 (.leaf 7740352620) .empty) (.leaf 7997109120)) (.node 8114483520 (.leaf 8041924800) (.leaf 8186538360))) (.node 9001312320 (.node 8465184000 (.leaf 8380532160) (.leaf 8779605120)) (.node 9078909840 (.leaf 9053044000) (.leaf 9104775680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7682154480 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10126476360 (.node 9777287520 (.node 9677519280 (.node 9558188640 (.leaf 9378214560) .empty) (.leaf 9692635680)) (.node 10043336160 (.leaf 9971281320) (.leaf 10115894880))) (.node 10417467060 (.node 10242872640 (.leaf 10160710560) (.leaf 10271971710)) (.node 10565200800 (.leaf 10553262720) (.leaf 10641945600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11406835440 (.node 11066600160 (.node 10967116160 (.node 10863652800 (.leaf 10815900480) .empty) (.leaf 11018847840)) (.node 11317299840 (.leaf 11240555040) (.leaf 11329237920))) (.node 11721790080 (.node 11610528930 (.leaf 11465033580) (.leaf 11639628000)) (.node 11766605760 (.leaf 11756024280) (.leaf 11839164480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10708457760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9156507360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6401795400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 25762376640 (.node 12725993280 (.node 12189864960 (.node 12105213120 (.leaf 12031699680) .empty) (.leaf 12504286080)) (.node 12803590800 (.leaf 12777724960) (.leaf 25661956320))) (.node 26242070400 (.node 26139278880 (.node 26072766720 (.leaf 25965324000) .empty) (.leaf 26216023680)) (.node 26509252770 (.leaf 26466723360) (.leaf 26538351840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 27469522080 (.node 27003936960 (.node 26804400480 (.node 26717423040 (.leaf 26665329600) .empty) (.leaf 26848741920)) (.node 27223035840 (.leaf 27103705200) (.leaf 27403009920))) (.node 27650582960 (.node 27572985440 (.leaf 27547119600) (.leaf 27624717120)) (.node 27702314640 (.leaf 27676448800) (.leaf 27728180480))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 26654748120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 28316040480 (.node 27892781280 (.node 27837089280 (.node 27825557760 (.leaf 27818710920) .empty) (.leaf 27847809990)) (.node 27993305340 (.leaf 27935107200) (.leaf 28068131520))) (.node 29040871860 (.node 28594686120 (.leaf 28400692320) (.leaf 28666740960)) (.node 29265350400 (.leaf 29099070000) (.leaf 29331862560))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 30229776720 (.node 29863959840 (.node 29690004960 (.node 29487057600 (.leaf 29386637280) .empty) (.leaf 29797447680)) (.node 29966751360 (.leaf 29940704640) (.leaf 30191404320))) (.node 30442104000 (.node 30379429080 (.leaf 30263032800) (.leaf 30390010560)) (.node 30573422880 (.leaf 30529081440) (.leaf 30728617920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 29380871520 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 27779912160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 31426995600 (.node 31297666400 (.node 31245934720 (.node 31194203040 (.leaf 31127690880) .empty) (.leaf 31271800560)) (.node 31349398080 (.leaf 31323532240) (.leaf 31401129760))) (.node 31659788160 (.node 31572490950 (.leaf 31550238720) (.leaf 31617462240)) (.node 31792812480 (.leaf 31717986300) (.leaf 32040721440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 33211738560 (.node 32990031360 (.node 32765552820 (.node 32391421920 (.leaf 32319367080) .empty) (.leaf 32823750960)) (.node 33105552480 (.leaf 33056543520) (.leaf 33111318240))) (.node 33713840160 (.node 33665385600 (.leaf 33522128640) (.leaf 33691432320)) (.node 33954457680 (.leaf 33916085280) (.leaf 33987713760))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 32125373280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 34918884000 (.node 34298103840 (.node 34220506320 (.node 34166784960 (.leaf 34114691520) .empty) (.leaf 34253762400)) (.node 34553067120 (.leaf 34417484640) (.leaf 34649334720))) (.node 35048213200 (.node 34996481520 (.leaf 34970615680) (.leaf 35022347360)) (.node 35125810720 (.leaf 35074079040) (.leaf 35151676560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 36116102880 (.node 35517493440 (.node 35384469120 (.node 35342143200 (.leaf 35297171910) .empty) (.leaf 35442667260)) (.node 35850054240 (.leaf 35765402400) (.leaf 36044048040))) (.node 36714712320 (.node 36548431920 (.leaf 36490233780) (.leaf 36635729130)) (.node 36884687840 (.leaf 36781224480) (.leaf 36936419520))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 35274919680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 34104110040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 30828386160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11911219320 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 37828791000 (.node 37438521120 (.node 37390066560 (.node 37379833920 (.leaf 37246809600) .empty) (.leaf 37416113280)) (.node 37679138640 (.leaf 37640766240) (.leaf 37712394720))) (.node 38142165600 (.node 37978443360 (.node 37945187280 (.leaf 37891465920) .empty) (.leaf 38022784800)) (.node 38374015680 (.leaf 38277748080) (.leaf 38643564960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 39066824160 (.node 38850491680 (.node 38772894160 (.node 38747028320 (.leaf 38721162480) .empty) (.leaf 38798760000)) (.node 38999600640 (.leaf 38876357520) (.leaf 39021852870))) (.node 39490083360 (.node 39167348220 (.leaf 39109150080) (.leaf 39242174400)) (.node 39602122560 (.leaf 39574735200) (.leaf 39613533960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 38695296640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 40661100480 (.node 40360410090 (.node 40214914740 (.node 40195515360 (.leaf 39917797920) .empty) (.leaf 40273112880)) (.node 40505905440 (.leaf 40439393280) (.leaf 40609368800))) (.node 41140794240 (.node 40971490560 (.leaf 40717535040) (.leaf 41104514880)) (.node 41365447200 (.leaf 41163202080) (.leaf 41403819600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 42419977600 (.node 41747465760 (.node 41669868240 (.node 41616146880 (.leaf 41553471960) .empty) (.leaf 41703124320)) (.node 42117546240 (.leaf 41866846560) (.leaf 42368245920))) (.node 42601038480 (.node 42471709280 (.leaf 42445843440) (.leaf 42523440960)) (.node 42833831040 (.leaf 42791505120) (.leaf 42892029180))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 41437075680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 39840783840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43997793840 (.node 43565464800 (.node 43326803520 (.node 43299416160 (.leaf 43214764320) .empty) (.leaf 43338214920)) (.node 43920196320 (.leaf 43642478880) (.leaf 43939595700))) (.node 44385781440 (.node 44230586400 (.node 44164074240 (.leaf 44085091050) .empty) (.leaf 44334049760)) (.node 44529891120 (.leaf 44442216000) (.leaf 44696171520))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45427805280 (.node 45186261120 (.node 45090128160 (.node 44887883040 (.leaf 44865475200) .empty) (.leaf 45128500560)) (.node 45340827840 (.leaf 45278152920) (.leaf 45394549200))) (.node 45842227200 (.node 45490404960 (.leaf 45472146720) (.leaf 45591527520)) (.node 46144658560 (.leaf 46092926880) (.leaf 46170524400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44829195840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 47051484480 (.node 46616710140 (.node 46516186080 (.node 46325719440 (.leaf 46248121920) .empty) (.leaf 46558512000)) (.node 46868902080 (.leaf 46691536320) (.leaf 47024097120))) (.node 47664276660 (.node 47290145760 (.leaf 47062895880) (.leaf 47644877280)) (.node 47809772010 (.leaf 47722474800) (.leaf 47838871080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 48910942080 (.node 48420852480 (.node 48166896960 (.node 48110462400 (.leaf 48006999040) .empty) (.leaf 48254572080)) (.node 48590156160 (.leaf 48553876800) (.leaf 48853181520))) (.node 49148329230 (.node 49065508800 (.leaf 49002833880) (.leaf 49119230160)) (.node 49316208480 (.leaf 49215085920) (.leaf 49566908160))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 47955267360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46196390240 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42966855360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 50454724320 (.node 50240867040 (.node 49921071200 (.node 49895205360 (.leaf 49869339520) .empty) (.leaf 49972802880)) (.node 50341391100 (.leaf 50283192960) (.leaf 50416217280))) (.node 51014826720 (.node 50776165440 (.node 50748778080 (.leaf 50593583040) .empty) (.leaf 50787576840)) (.node 51378687360 (.leaf 51369558240) (.leaf 51447155760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 52577862480 (.node 51979253040 (.node 51835143360 (.node 51731680000 (.leaf 51679948320) .empty) (.leaf 51891577920)) (.node 52278557760 (.leaf 52145533440) (.leaf 52314837120))) (.node 52873010190 (.node 52790189760 (.leaf 52727514840) (.leaf 52843911120)) (.node 52943679360 (.leaf 52939766880) (.leaf 53018505540))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 51534452970 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 53697483840 (.node 53568154640 (.node 53490557120 (.node 53464691280 (.leaf 53291589120) .empty) (.leaf 53542288800)) (.node 53619886320 (.leaf 53594020480) (.leaf 53645752160))) (.node 54140898240 (.node 54007873920 (.leaf 53965548000) (.leaf 54066072060)) (.node 54240666480 (.leaf 54179405280) (.leaf 54318264000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 55616258880 (.node 55192999680 (.node 55094239200 (.node 54939044160 (.leaf 54739507680) .empty) (.leaf 55103368320)) (.node 55456360960 (.leaf 55404629280) (.leaf 55559824320))) (.node 56003238720 (.node 55723187520 (.leaf 55703934000) (.leaf 55870214400)) (.node 56452195800 (.leaf 56297000760) (.leaf 56568592080))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 54512257800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 53040889440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 57292835600 (.node 57016270080 (.node 56743186500 (.node 56668360320 (.leaf 56664447840) .empty) (.leaf 56765570400)) (.node 57215238080 (.leaf 57189372240) (.leaf 57266969760))) (.node 57422164800 (.node 57344567280 (.leaf 57318701440) (.leaf 57370433120)) (.node 57690228960 (.leaf 57517669440) (.leaf 57732554880))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 58818920160 (.node 58081743720 (.node 57965347440 (.node 57865579200 (.leaf 57848951160) .empty) (.leaf 58042944960)) (.node 58464188640 (.leaf 58236938760) (.leaf 58663725120))) (.node 59129310240 (.node 58830005520 (.leaf 58828049280) (.leaf 58917680640)) (.node 59428614960 (.leaf 59340939840) (.leaf 59447868480))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 57790753020 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 60490251360 (.node 60293273040 (.node 60176876760 (.node 60021681720 (.leaf 59727919680) .empty) (.leaf 60215675520)) (.node 60393041280 (.leaf 60322372110) (.leaf 60467867460))) (.node 60991650720 (.node 60914053200 (.leaf 60740951040) (.leaf 60939919040)) (.node 61043382400 (.leaf 61017516560) (.leaf 61069248240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 61767625920 (.node 61515433980 (.node 61414909920 (.node 61242350400 (.leaf 61146845760) .empty) (.leaf 61457235840)) (.node 61660929330 (.leaf 61590260160) (.leaf 61690028400))) (.node 62552730240 (.node 61961619720 (.leaf 61806424680) (.leaf 62388406080)) (.node 62642361600 (.leaf 62554686480) (.leaf 62853991200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 61095114080 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 59594895360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56597691150 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 49817607840 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 36992854080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 43 8 21882500640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 57266969760 =
      [0, 8380532160, 8380532160, 11639628000, 11639628000, 23279256000, 23279256000, 34453298880, 34453298880, 40971490560, 41437075680, 41437075680, 41902660800, 41902660800, 45627341760, 45627341760, 67509842400, 67509842400, 78218300160, 89857928160, 89857928160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 8 57266969760 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 43 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 43 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 43 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 43 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 43 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 43 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 43 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 43 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 43 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 43 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 43 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 43 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 43 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 43 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 43 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 43 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 43 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 43 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 43 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 43 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 43 8 20 phases = true := by
  decide +kernel

theorem exactSample_43_8 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 43 8 (by decide) 21882500640 57266969760 phases ?_ phasesBound witnessGap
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
