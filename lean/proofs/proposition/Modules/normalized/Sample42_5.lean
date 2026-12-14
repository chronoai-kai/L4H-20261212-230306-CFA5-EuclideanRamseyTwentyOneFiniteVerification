import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 775975200 (.node 447678000 (.node 317444400 (.leaf 0) (.leaf 387987600)) (.node 698377680 (.leaf 581981400) .empty)) (.node 984891600 (.node 931170240 (.leaf 890089200) .empty) (.node 1286485200 (.leaf 1163962800) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1985583600 (.node 1745944200 (.node 1629547920 (.leaf 1551950400) .empty) (.node 1939938000 (.leaf 1798851600) .empty)) (.node 2327925600 (.node 2222110800 (.leaf 2095133040) .empty) (.node 2645370000 (.leaf 2618916300) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3614410800 (.node 3259095840 (.node 3026303280 (.leaf 2909907000) (.leaf 3218014800)) (.node 3491888400 (.leaf 3312817200) .empty)) (.node 3957473520 (.node 3879876000 (.leaf 3724680960) .empty) (.node 4126777200 (.leaf 4073869800) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4946841900 (.node 4423058640 (.node 4313509200 (.leaf 4267863600) .empty) (.node 4655851200 (.leaf 4550036400) .empty)) (.node 5354228880 (.node 5103529200 (.leaf 4973295600) .empty) (.node 5640742800 (.leaf 5587021440) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4190266080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2775603600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6454702800 (.node 6285399120 (.node 6177956400 (.leaf 6052606560) (.leaf 6207801600)) (.node 6432426000 (.leaf 6401795400) .empty)) (.node 6641434800 (.node 6595789200 (.leaf 6518191680) .empty) (.node 6877962000 (.leaf 6750984240) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7914947040 (.node 7431454800 (.node 7371764400 (.leaf 7274767500) .empty) (.node 7736929200 (.leaf 7682154480) .empty)) (.node 8380532160 (.node 8147739600 (.leaf 7968668400) .empty) (.node 8613324720 (.leaf 8505882000) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6983776800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9078909840 (.node 8846117280 (.node 8782628400 (.leaf 8760351600) .empty) (.node 8969360400 (.leaf 8923714800) .empty)) (.node 9602693100 (.node 9311702400 (.leaf 9205887600) .empty) (.node 10010080080 (.leaf 9699690000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10941250320 (.node 10687294800 (.node 10475665200 (.leaf 10296594000) .empty) (.node 10833807600 (.leaf 10708457760) .empty)) (.node 11174042880 (.node 11110554000 (.leaf 11057646600) .empty) (.node 11406835440 (.leaf 11251640400) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10064854800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8729721000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5819814000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12415603200 (.node 12027615600 (.node 11639628000 (.leaf 11578366800) (.leaf 11930618700)) (.node 12392780400 (.leaf 12338005680) .empty)) (.node 13015220400 (.node 12803590800 (.leaf 12624519600) .empty) (.node 13161733200 (.leaf 13036383360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13861738800 (.node 13501968480 (.node 13488274800 (.leaf 13438479600) .empty) (.node 13734761040 (.leaf 13698946800) .empty)) (.node 14355541200 (.node 13967553600 (.leaf 13906292400) .empty) (.node 14720706000 (.leaf 14665931280) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13385572200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15713497800 (.node 15343146000 (.node 14952445200 (.leaf 14840525700) (.leaf 15131516400)) (.node 15489658800 (.leaf 15364308960) .empty)) (.node 15829894080 (.node 15816200400 (.leaf 15766405200) .empty) (.node 16295479200 (.leaf 16026872400) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17459442000 (.node 16993856880 (.node 16724307600 (.leaf 16683466800) .empty) (.node 17168451300 (.leaf 17071454400) .empty)) (.node 17817584400 (.node 17692234560 (.leaf 17671071600) .empty) (.node 17925027120 (.leaf 17847429600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16528271760 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14743528800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18856197360 (.node 18235417200 (.node 18144126000 (.leaf 18094330800) (.leaf 18157819680)) (.node 18623404800 (.leaf 18354798000) .empty)) (.node 19239620400 (.node 19052233200 (.leaf 19011392400) .empty) (.node 19496376900 (.leaf 19321782480) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20369349000 (.node 20145510000 (.node 19998997200 (.leaf 19787367600) .empty) (.node 20252952720 (.leaf 20175355200) .empty)) (.node 20485745280 (.node 20472051600 (.leaf 20422256400) .empty) (.node 20682723600 (.leaf 20563342800) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19575738000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21649708080 (.node 21219937200 (.node 21184122960 (.leaf 20951330400) .empty) (.node 21567546000 (.leaf 21339318000) .empty)) (.node 21903663600 (.node 21870248400 (.leaf 21824302500) .empty) (.node 22326922800 (.leaf 22115293200) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 22891268400 (.node 22697274600 (.node 22580878320 (.leaf 22503280800) .empty) (.node 22813670880 (.leaf 22750182000) .empty)) (.node 23279256000 (.node 23046463440 (.leaf 23010649200) .empty) (.node 23547862800 (.leaf 23512048560) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22473435600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 20718537840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18041423400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11533813200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 24231589200 (.node 23977633680 (.node 23861237400 (.leaf 23744841120) (.leaf 23895471600)) (.node 24198174000 (.leaf 24152228100) .empty)) (.node 24908803920 (.node 24654848400 (.leaf 24443218800) .empty) (.node 25025200200 (.leaf 24990966000) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 51320178000 (.node 25374389040 (.node 25338574800 (.leaf 25219194000) .empty) (.node 51303898800 (.leaf 25607181600) .empty)) (.node 51602350800 (.node 51505353900 (.leaf 51447155760) .empty) (.node 51912740880 (.leaf 51796344600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25141596480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 52843911120 (.node 52652199600 (.node 52557397200 (.leaf 52378326000) (.leaf 52611118560)) (.node 52766313600 (.leaf 52745893200) .empty)) (.node 53094610800 (.node 53076703680 (.leaf 52960307400) .empty) (.node 53224844400 (.leaf 53154301200) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 53930276400 (.node 53747694000 (.node 53648103600 (.leaf 53631824400) .empty) (.node 53833279500 (.leaf 53775081360) .empty)) (.node 54706251600 (.node 54473459040 (.leaf 54240666480) .empty) (.node 54980125200 (.leaf 54939044160) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 53542288800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 52145533440 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 55552770000 (.node 55404629280 (.node 55129510800 (.leaf 55094239200) (.leaf 55288233000)) (.node 55482226800 (.leaf 55422536400) .empty)) (.node 55959750000 (.node 55870214400 (.leaf 55637421840) .empty) (.node 56075619600 (.leaf 55976029200) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 57457436400 (.node 56801384640 (.node 56258202000 (.leaf 56161205100) .empty) (.node 57266969760 (.leaf 57034177200) .empty)) (.node 57750462000 (.node 57732554880 (.leaf 57616158600) .empty) (.node 57880695600 (.leaf 57810152400) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 56103006960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 58430932560 (.node 58287675600 (.node 58198140000 (.leaf 57965347440) .empty) (.node 58403545200 (.leaf 58303954800) .empty)) (.node 58824889200 (.node 58586127600 (.leaf 58489130700) .empty) (.node 59499039600 (.leaf 59362102800) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 60138078000 (.node 59944084200 (.node 59827687920 (.leaf 59785362000) .empty) (.node 60078387600 (.leaf 60060480480) .empty)) (.node 60293273040 (.node 60219759600 (.leaf 60208621200) .empty) (.node 60615601200 (.leaf 60526065600) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 59594895360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 57891834000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 55073818800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 61826965200 (.node 61152814800 (.node 60817056300 (.leaf 60758858160) (.leaf 60914053200)) (.node 61690028400 (.leaf 61302040800) .empty)) (.node 62155613520 (.node 62113287600 (.leaf 61922820960) .empty) (.node 62388406080 (.leaf 62272009800) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 63086783760 (.node 62853991200 (.node 62621198640 (.leaf 62536546800) .empty) (.node 63037774800 (.leaf 62943526800) .empty)) (.node 63629966400 (.node 63480740400 (.leaf 63241978800) .empty) (.node 64017954000 (.leaf 63726963300) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 62466003600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 64864472400 (.node 64599935400 (.node 64441213200 (.leaf 64250746560) (.leaf 64483539120)) (.node 64793929200 (.leaf 64716331680) .empty)) (.node 65250385200 (.node 65181916800 (.leaf 64949124240) .empty) (.node 65365700400 (.leaf 65271452400) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 66482816400 (.node 65957892000 (.node 65808666000 (.leaf 65569904400) .empty) (.node 66345879600 (.leaf 66054888900) .empty)) (.node 66769138800 (.node 66733867200 (.leaf 66578672160) .empty) (.node 66927861000 (.leaf 66811464720) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 65414709360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 64154890800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 67742634960 (.node 67509842400 (.node 67192398000 (.leaf 67121854800) (.leaf 67277049840)) (.node 67599378000 (.leaf 67578310800) .empty)) (.node 68382814500 (.node 68183715600 (.leaf 68136591600) .empty) (.node 69061792800 (.leaf 68673805200) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 69837768000 (.node 69372182880 (.node 69255786600 (.leaf 69139390320) .empty) (.node 69604975440 (.leaf 69449780400) .empty)) (.node 70464517200 (.node 70070560560 (.leaf 69906236400) .empty) (.node 70710740100 (.leaf 70511641200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 69097064400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 71777706000 (.node 71467315920 (.node 71424990000 (.leaf 71389718400) .empty) (.node 71700108480 (.leaf 71583712200) .empty)) (.node 72398486160 (.node 72234162000 (.leaf 72165693600) .empty) (.node 72631278720 (.leaf 72553681200) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 73795241520 (.node 73038665700 (.node 72906397200 (.leaf 72792442800) .empty) (.node 73752915600 (.leaf 73329656400) .empty)) (.node 74028034080 (.node 73911637800 (.leaf 73866870000) .empty) (.node 74493619200 (.leaf 74105631600) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 72747675000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 71001730800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 67044257280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 60731470800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 23667243600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 42 5 23279256000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (42 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 0, 4655851200, 8147739600, 8147739600, 31426995600, 31426995600, 31426995600, 41902660800, 41902660800, 45394549200, 45394549200, 50050400400, 55870214400, 69837768000, 69837768000, 73329656400, 77985507600, 88461172800, 88461172800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 42 5 18623404800 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 42 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 42 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 42 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 42 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 42 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 42 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 42 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 42 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 42 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 42 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 42 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 42 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 42 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 42 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 42 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 42 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 42 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 42 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 42 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 42 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 42 5 20 phases = true := by
  decide +kernel

theorem exactSample_42_5 :
    ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 42 5 (by decide) 23279256000 18623404800 phases ?_ phasesBound witnessGap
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
