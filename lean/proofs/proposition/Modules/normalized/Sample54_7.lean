import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 864658080 (.node 99768240 (.node 63488880 (.leaf 33256080) (.leaf 66512160)) (.node 232792560 (.leaf 174594420) (.leaf 698377680))) (.node 1307219760 (.node 1163962800 (.leaf 931170240) (.leaf 1199777040)) (.node 1513151640 (.leaf 1396755360) (.leaf 1671873840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2095133040 (.node 1862340480 (.leaf 1714199760) (.leaf 1876034160)) (.node 2327925600 (.leaf 2119637520) (.leaf 2527462080))) (.node 3026303280 (.node 2752429680 (.leaf 2677114440) (.leaf 2793510720)) (.node 3322584720 (.leaf 3292351920) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1696060080 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 3957473520 (.node 3433690260 (.leaf 3358864080) (.leaf 3491888400)) (.node 4190266080 (.leaf 4123753920) (.leaf 4351430160))) (.node 4772247480 (.node 4566315600 (.leaf 4458872880) (.leaf 4655851200)) (.node 4955155920 (.leaf 4930969680) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6052606560 (.node 5587021440 (.node 5354228880 (.leaf 5121436320) (.leaf 5476751280)) (.node 5819814000 (.leaf 5786557920) (.leaf 6011525520))) (.node 6584703840 (.node 6551447760 (.leaf 6285399120) (.leaf 6581680560)) (.node 6692786100 (.leaf 6617959920) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4973295600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3325608000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7914947040 (.node 7610526000 (.node 7216569360 (.leaf 6887921040) (.leaf 7449361920)) (.node 7717968720 (.leaf 7682154480) (.leaf 7825411440))) (.node 8380532160 (.node 8214251760 (.leaf 8031343320) (.leaf 8232391440)) (.node 8735847120 (.leaf 8613324720) (.leaf 8846117280))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9883102320 (.node 9544494960 (.node 9270621360 (.leaf 9078909840) (.leaf 9311702400)) (.node 9843799680 (.leaf 9840776400) (.leaf 9877055760))) (.node 10475665200 (.node 10010080080 (.leaf 9951881940) (.leaf 10147016880)) (.node 10869621840 (.leaf 10708457760) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9045653760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11639628000 (.node 11406835440 (.node 11174042880 (.leaf 10977064560) (.leaf 11290439160)) (.node 11491487280 (.leaf 11473347600) (.leaf 11506603680))) (.node 12570798240 (.node 12092960880 (.leaf 11872420560) (.leaf 12304749600)) (.node 13036383360 (.leaf 12803590800) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13967553600 (.node 13210977780 (.node 13136151600 (.leaf 13102895520) (.leaf 13142198160)) (.node 13406112720 (.leaf 13269175920) (.leaf 13734761040))) (.node 14236160400 (.node 14128717680 (.leaf 14021274960) (.leaf 14200346160)) (.node 14433138720 (.leaf 14282508240) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13099872240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10941250320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6750984240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15829894080 (.node 14898723840 (.node 14750583120 (.leaf 14732443440) (.leaf 14765699520)) (.node 15352056720 (.leaf 15131516400) (.leaf 15563845440))) (.node 16358968080 (.node 16062686640 (.leaf 15888092220) (.leaf 16295479200)) (.node 16401294000 (.leaf 16395247440) (.leaf 16528271760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17692234560 (.node 17387813520 (.node 17226649440 (.leaf 16993856880) (.leaf 17280370800)) (.node 17495256240 (.leaf 17459442000) (.leaf 17541604080))) (.node 18009678960 (.node 17925027120 (.leaf 17808630840) (.leaf 17991539280)) (.node 18058051440 (.leaf 18024795360) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16665208560 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19654343280 (.node 19088989920 (.node 18709170480 (.leaf 18390612240) (.leaf 18822941280)) (.node 19321782480 (.leaf 19147188060) (.leaf 19554575040))) (.node 20485745280 (.node 19787367600 (.leaf 19660389840) (.leaf 20020160160)) (.node 20646909360 (.leaf 20539466640) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21311100720 (.node 21184122960 (.node 20951330400 (.leaf 20800699920) (.leaf 21067726680)) (.node 21268774800 (.leaf 21250635120) (.leaf 21283891200))) (.node 21677095440 (.node 21416915520 (.leaf 21317147280) (.leaf 21649708080)) (.node 22082037120 (.leaf 21968266320) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20718537840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18157819680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23691119760 (.node 22919485680 (.node 22580878320 (.leaf 22406283900) (.leaf 22913439120)) (.node 23279256000 (.leaf 23046463440) (.leaf 23512048560))) (.node 23977633680 (.node 23798562480 (.leaf 23744841120) (.leaf 23906005200)) (.node 24210426240 (.leaf 24059795760) (.leaf 24326822520))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 25325380080 (.node 24570196560 (.node 24527870640 (.leaf 24509730960) (.leaf 24542987040)) (.node 24908803920 (.leaf 24576243120) (.leaf 24936191280))) (.node 26172534960 (.node 25665379740 (.leaf 25607181600) (.leaf 25839974160)) (.node 26305559280 (.leaf 26178581520) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 24443218800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27469522080 (.node 27003936960 (.node 26771144400 (.leaf 26538351840) (.leaf 26950215600)) (.node 27165101040 (.leaf 27057658320) (.leaf 27236729520))) (.node 27802082880 (.node 27702314640 (.leaf 27585918360) (.leaf 27786966480)) (.node 27835338960 (.leaf 27829292400) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 29431630800 (.node 28866277440 (.node 28400692320 (.leaf 28195287120) (.leaf 28584475920)) (.node 29071682640 (.leaf 28924475580) (.leaf 29099070000))) (.node 29681051400 (.node 29464886880 (.leaf 29437677360) (.leaf 29564655120)) (.node 30030240240 (.leaf 29797447680) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 28167899760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 26421955560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22348085760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14549535000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 61665523920 (.node 61032731760 (.node 60758858160 (.leaf 30263032800) (.leaf 60991650720)) (.node 61224443280 (.leaf 61108047000) (.leaf 61457235840))) (.node 62070961680 (.node 61909127280 (.leaf 61690028400) (.leaf 61922820960)) (.node 62113287600 (.leaf 62089101360) (.leaf 62155613520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 63086783760 (.node 62585384400 (.node 62388406080 (.leaf 62370498960) (.leaf 62477941680)) (.node 62920503360 (.leaf 62621198640) (.leaf 63028585620))) (.node 63751905360 (.node 63718649280 (.leaf 63552368880) (.leaf 63721672560)) (.node 64017954000 (.leaf 63785161440) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 62272009800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 65348197200 (.node 64949124240 (.node 64483539120 (.leaf 64367142840) (.leaf 64716331680)) (.node 65168223120 (.leaf 65022637680) (.leaf 65181916800))) (.node 65531105640 (.node 65381453280 (.leaf 65372383440) (.leaf 65414709360)) (.node 65647501920 (.leaf 65629594800) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 66977745120 (.node 66179599200 (.node 65880294480 (.leaf 65844480240) (.leaf 66044618640)) (.node 66345879600 (.leaf 66287681460) (.leaf 66811464720))) (.node 67044257280 (.node 67011001200 (.leaf 66980768400) (.leaf 67023094320)) (.node 67509842400 (.leaf 67277049840) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 65737037520 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 64250746560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 68631479280 (.node 68281733520 (.node 67975427520 (.leaf 67742634960) (.leaf 68208220080)) (.node 68441012640 (.leaf 68427318960) (.leaf 68607293040))) (.node 68906597760 (.node 68673805200 (.leaf 68640549120) (.leaf 68888690640)) (.node 69139390320 (.leaf 68996133360) (.leaf 69303714480))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 70768938240 (.node 70239864240 (.node 69604975440 (.leaf 69546777300) (.leaf 70070560560)) (.node 70282190160 (.leaf 70270097040) (.leaf 70303353120))) (.node 71467315920 (.node 71001730800 (.leaf 70885334520) (.leaf 71234523360)) (.node 71700108480 (.leaf 71638847280) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 69438695040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72398486160 (.node 72040343760 (.node 71899644960 (.leaf 71890575120) (.leaf 71932901040)) (.node 72165693600 (.leaf 72147786480) (.leaf 72255229200))) (.node 72864071280 (.node 72697790880 (.leaf 72562810320) (.leaf 72805873140)) (.node 73439205840 (.leaf 73329656400) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74493619200 (.node 74028034080 (.node 73541286000 (.leaf 73529192880) (.leaf 73562448960)) (.node 74260826640 (.leaf 74144430360) (.leaf 74360594880))) (.node 75149670960 (.node 74897943120 (.leaf 74726411760) (.leaf 75125484720)) (.node 75191996880 (.leaf 75158740800) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 73498960080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71866388880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 67626238680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 76064968980 (.node 75657582000 (.node 75424789440 (.leaf 75406882320) (.leaf 75514325040)) (.node 75890374560 (.leaf 75821906160) (.leaf 75956886720))) (.node 76788288720 (.node 76588752240 (.leaf 76123167120) (.leaf 76698301680)) (.node 76821544800 (.leaf 76800381840) (.leaf 77287129920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 78417836640 (.node 77985507600 (.node 77619690720 (.leaf 77519922480) (.leaf 77752715040)) (.node 78384580560 (.leaf 78255056880) (.leaf 78408766800))) (.node 78683885280 (.node 78558535440 (.leaf 78451092720) (.leaf 78665978160)) (.node 78916677840 (.leaf 78742083420) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 77403526200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 80662622040 (.node 80047384560 (.node 79847848080 (.leaf 79382262960) (.leaf 79957397520)) (.node 80080640640 (.leaf 80059477680) (.leaf 80546225760))) (.node 81011810880 (.node 80833793040 (.leaf 80779018320) (.leaf 80878786560)) (.node 81514152720 (.leaf 81244603440) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 82641358800 (.node 81925074000 (.node 81710188560 (.leaf 81676932480) (.leaf 81817631280)) (.node 82001179260 (.leaf 81942981120) (.leaf 82408566240))) (.node 83306480400 (.node 83106943920 (.leaf 82874151360) (.leaf 83216493360)) (.node 83339736480 (.leaf 83318573520) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 81667862640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 79149470400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 84926958480 (.node 84137882400 (.node 84038114160 (.leaf 83921717880) (.leaf 84092888880)) (.node 84503699280 (.leaf 84270906720) (.leaf 84871266480))) (.node 85184169840 (.node 84969284400 (.leaf 84936028320) (.leaf 85076727120)) (.node 85260275100 (.leaf 85202076960) (.leaf 85900454640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 87297210000 (.node 86598832320 (.node 86565576240 (.leaf 86366039760) (.leaf 86577669360)) (.node 87064417440 (.leaf 86831624880) (.leaf 87180813720))) (.node 88130362320 (.node 87396978240 (.leaf 87351984720) (.leaf 87762795120)) (.node 88335822960 (.leaf 88228380240) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 86133247200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 89857928160 (.node 89392343040 (.node 89159550480 (.leaf 88519370940) (.leaf 89275946760)) (.node 89824672080 (.leaf 89625135600) (.leaf 89836765200))) (.node 90439909560 (.node 89891184240 (.leaf 89879091120) (.leaf 90323513280)) (.node 90611080560 (.leaf 90556305840) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 92418646320 (.node 91594918800 (.node 91380033360 (.leaf 91254683520) (.leaf 91487476080)) (.node 91778466780 (.leaf 91720268640) (.leaf 92318878080))) (.node 93083767920 (.node 92651438880 (.leaf 92535042600) (.leaf 92884231440)) (.node 93117024000 (.leaf 93095861040) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 90656074080 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 88461172800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 83805321600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75299439600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 30209311440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 54 7 26538351840) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (54 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 81244603440 =
      [0, 0, 5121436320, 16761064320, 20951330400, 26072766720, 30263032800, 33522128640, 40505905440, 42833831040, 42833831040, 47489682240, 48886437600, 51214363200, 51679948320, 55870214400, 82408566240, 82408566240, 105687822240, 111740428800, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 54 7 81244603440 = 26538351840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 54 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 54 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 54 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 54 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 54 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 54 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 54 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 54 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 54 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 54 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 54 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 54 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 54 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 54 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 54 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 54 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 54 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 54 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 54 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 54 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 54 7 20 phases = true := by
  decide +kernel

theorem exactSample_54_7 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26538351840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 54 7 (by decide) 26538351840 81244603440 phases ?_ phasesBound witnessGap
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
