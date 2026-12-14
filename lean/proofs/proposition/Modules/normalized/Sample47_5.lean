import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 918918000 (.node 387987600 (.node 166280400 (.node 105814800 (.leaf 77597520) .empty) (.leaf 232792560)) (.node 740703600 (.leaf 498841200) (.leaf 805820400))) (.node 1551950400 (.node 1034633600 (.node 997682400 (.leaf 931170240) .empty) (.leaf 1300899600)) (.node 1701176400 (.leaf 1681279600) (.leaf 1745944200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2494206000 (.node 2198596400 (.node 2095133040 (.node 2036934900 (.leaf 1939938000) .empty) (.leaf 2161645200)) (.node 2405523120 (.leaf 2238390000) (.leaf 2433740400))) (.node 3026303280 (.node 2715913200 (.leaf 2560718160) (.leaf 2826766800)) (.node 3133746000 (.leaf 3068629200) (.leaf 3259095840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1891439550 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 4073869800 (.node 3782879100 (.node 3628825200 (.leaf 3362559200) .empty) (.leaf 3879876000)) (.node 4349545200 (.leaf 4267863600) (.leaf 4364860500))) (.node 4733448720 (.node 4526522000 (.leaf 4489570800) (.leaf 4566315600)) (.node 4785180400 (.leaf 4761666000) (.leaf 4822131600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5956750800 (.node 5409003600 (.node 5354228880 (.node 5154692400 (.leaf 5043838800) .empty) (.leaf 5396554800)) (.node 5587021440 (.leaf 5461671600) (.leaf 5653533600))) (.node 6256300050 (.node 6110804700 (.leaf 6031443600) (.leaf 6207801600)) (.node 6595789200 (.leaf 6401795400) (.leaf 6677470800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4888643760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3325608000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7371764400 (.node 7089591600 (.node 6894241200 (.node 6854447600 (.leaf 6817496400) .empty) (.leaf 7061374320)) (.node 7150057200 (.leaf 7113106000) (.leaf 7216569360))) (.node 7789597200 (.node 7724480400 (.node 7682154480 (.leaf 7482618000) .empty) (.leaf 7736929200)) (.node 7981459200 (.leaf 7914947040) (.leaf 8359369200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9145422000 (.node 8812861200 (.node 8584225650 (.node 8535727200 (.leaf 8480300400) .empty) (.leaf 8729721000)) (.node 8923714800 (.leaf 8846117280) (.leaf 9078909840))) (.node 9441031600 (.node 9222166800 (.leaf 9182373200) (.leaf 9389299920)) (.node 9699690000 (.leaf 9544494960) (.leaf 10010080080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8438730300 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10766655900 (.node 10309384800 (.node 10117522800 (.node 10108098000 (.leaf 10064854800) .empty) (.leaf 10242872640)) (.node 10654736400 (.leaf 10475665200) (.leaf 10687294800))) (.node 11057646600 (.node 10863652800 (.leaf 10808226000) (.leaf 10912151250)) (.node 11174042880 (.leaf 11140786800) (.leaf 11251640400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12380331600 (.node 11845033200 (.node 11550092400 (.node 11510298800 (.leaf 11473347600) .empty) (.leaf 11717225520)) (.node 12027615600 (.leaf 11872420560) (.leaf 12338005680))) (.node 12637310400 (.node 12436023600 (.leaf 12392780400) (.leaf 12544932400)) (.node 12982662000 (.leaf 12803590800) (.leaf 12997584600))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11406835440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10052406000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6750984240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13801273200 (.node 13385572200 (.node 13191578400 (.node 13136151600 (.leaf 13094581500) .empty) (.leaf 13240076850)) (.node 13501968480 (.leaf 13468712400) (.leaf 13734761040))) (.node 14355541200 (.node 14172958800 (.node 13878018000 (.leaf 13838224400) .empty) (.leaf 14200346160)) (.node 14708257200 (.leaf 14665931280) (.leaf 14872858000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15568002450 (.node 15343146000 (.node 15310587600 (.node 15131516400 (.leaf 15015120120) .empty) (.leaf 15325510200)) (.node 15464077200 (.leaf 15422507100) (.leaf 15519504000))) (.node 15866650800 (.node 15796638000 (.leaf 15713497800) (.leaf 15829894080)) (.node 16062686640 (.leaf 15978034800) (.leaf 16129198800))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14965236000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17459442000 (.node 16942125200 (.node 16628040000 (.node 16528271760 (.leaf 16500884400) .empty) (.leaf 16683466800)) (.node 17036182800 (.leaf 16993856880) (.leaf 17200783600))) (.node 17750432700 (.node 17653435800 (.leaf 17638513200) (.leaf 17671071600)) (.node 17847429600 (.leaf 17792002800) (.leaf 18041423400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 18955965600 (.node 18457124400 (.node 18281062800 (.node 18194576400 (.leaf 18157819680) .empty) (.leaf 18305960400)) (.node 18828810000 (.leaf 18533869200) (.leaf 18856197360))) (.node 19321782480 (.node 19071082800 (.leaf 19011392400) (.leaf 19270050800)) (.node 19787367600 (.leaf 19528709200) (.leaf 19932862950))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18124563600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16205943600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 20608988400 (.node 20175355200 (.node 20078358300 (.node 19998997200 (.leaf 19981361400) .empty) (.leaf 20119928400)) (.node 20452489200 (.leaf 20369349000) (.leaf 20485745280))) (.node 21283891200 (.node 20785050000 (.leaf 20633886000) (.leaf 21184122960)) (.node 21399008400 (.leaf 21339318000) (.leaf 21597976400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 22406283900 (.node 22260788550 (.node 21960098160 (.node 21856634800 (.leaf 21649708080) .empty) (.leaf 22115293200)) (.node 22309287000 (.leaf 22294364400) (.leaf 22326922800))) (.node 22780414800 (.node 22503280800 (.leaf 22447854000) (.leaf 22697274600)) (.node 22936914000 (.leaf 22813670880) (.leaf 22961811600))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21625203600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24288023760 (.node 23953129200 (.node 23667243600 (.node 23611816800 (.leaf 23112975600) .empty) (.leaf 23726934000)) (.node 24110658000 (.leaf 23977633680) (.leaf 24184560400))) (.node 24637212600 (.node 24588714150 (.leaf 24443218800) (.leaf 24622290000)) (.node 24701877200 (.leaf 24654848400) (.leaf 24717092400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 25939742400 (.node 25264839600 (.node 24908803920 (.node 24831206400 (.leaf 24775779600) .empty) (.leaf 25141596480)) (.node 25348523200 (.leaf 25289737200) (.leaf 25924626000))) (.node 26305559280 (.node 25995169200 (.leaf 25956370440) (.leaf 26054859600)) (.node 26512486000 (.leaf 26438583600) (.leaf 26615949360))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 24734209500 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23020597600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19966438800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13015220400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 27159132000 (.node 27029802800 (.node 26965138200 (.node 26950215600 (.leaf 26916639750) .empty) (.leaf 26982774000)) (.node 27062135100 (.leaf 27045018000) (.leaf 27103705200))) (.node 27617662800 (.node 27469522080 (.node 27383756400 (.leaf 27236729520) .empty) (.leaf 27487429200)) (.node 28252551600 (.leaf 27676448800) (.leaf 28267668000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 29293063800 (.node 28943874960 (.node 28766509200 (.node 28633484880 (.leaf 28382785200) .empty) (.leaf 28840411600)) (.node 29244565350 (.leaf 29099070000) (.leaf 29254265040))) (.node 29431630800 (.node 29372943600 (.leaf 29357728400) (.leaf 29390060700)) (.node 29564655120 (.leaf 29487057600) (.leaf 29711682000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 28323094800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 30961410480 (.node 30595593600 (.node 29945588400 (.node 29875045200 (.leaf 29815354800) .empty) (.leaf 30580477200)) (.node 30710710800 (.leaf 30651020400) (.leaf 30728617920))) (.node 31168337200 (.node 31136004900 (.leaf 31094434800) (.leaf 31153122000)) (.node 31271800560 (.leaf 31233001800) (.leaf 31426995600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 63500637200 (.node 63290477250 (.node 63144981900 (.node 63086783760 (.leaf 63020271600) .empty) (.leaf 63241978800)) (.node 63435972600 (.leaf 63333270000) (.leaf 63480740400))) (.node 63881017200 (.node 63552368880 (.leaf 63519112800) (.leaf 63629966400)) (.node 64147283200 (.leaf 64017954000) (.leaf 64250746560))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 62983320400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 29797447680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 65311246000 (.node 64949124240 (.node 64683075600 (.node 64441213200 (.leaf 64376096400) .empty) (.leaf 64793929200)) (.node 65076102000 (.leaf 65015636400) (.leaf 65181916800))) (.node 65618402850 (.node 65472907500 (.node 65414709360 (.leaf 65348197200) .empty) (.leaf 65569904400)) (.node 65710990800 (.leaf 65661195600) (.leaf 65725099440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 66769138800 (.node 65957892000 (.node 65847038400 (.node 65828562800 (.leaf 65808666000) .empty) (.leaf 65880294480)) (.node 66578672160 (.leaf 66345879600) (.leaf 66704022000))) (.node 67404027600 (.node 67121854800 (.leaf 67011001200) (.leaf 67343562000)) (.node 67639171600 (.leaf 67509842400) (.leaf 67676122800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 65763898200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 68091823800 (.node 67946328450 (.node 67800833100 (.node 67742634960 (.leaf 67703836200) .empty) (.leaf 67897830000)) (.node 68038916400 (.leaf 67989121200) (.leaf 68053025040))) (.node 68208220080 (.node 68156488400 (.leaf 68136591600) (.leaf 68174964000)) (.node 68906597760 (.leaf 68673805200) (.leaf 69031947600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 70004048400 (.node 69731953200 (.node 69671487600 (.node 69569161200 (.leaf 69449780400) .empty) (.leaf 69721371720)) (.node 69837768000 (.leaf 69769299600) (.leaf 69967097200))) (.node 70128758700 (.node 70031761800 (.leaf 70021551600) (.leaf 70070560560)) (.node 70274254050 (.leaf 70225755600) (.leaf 70317046800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 69338926800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 67693626000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 64262998800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 71334291600 (.node 70502889600 (.node 70464517200 (.node 70419749400 (.leaf 70380950640) .empty) (.leaf 70484414000)) (.node 71001730800 (.leaf 70536145680) (.leaf 71234523360))) (.node 72097225200 (.node 71897086800 (.node 71666852400 (.leaf 71648376800) .empty) (.leaf 72059878800)) (.node 72295022800 (.leaf 72165693600) (.leaf 72359687400))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 72864071280 (.node 72747675000 (.node 72694767600 (.node 72553681200 (.leaf 72456684300) .empty) (.leaf 72708876240)) (.node 72812339600 (.leaf 72792442800) (.leaf 72830815200))) (.node 73562448960 (.node 73329656400 (.leaf 73019266320) (.leaf 73452178800)) (.node 73976302400 (.leaf 73662217200) (.leaf 73994778000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 72398486160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74881606800 (.node 74639114550 (.node 74493619200 (.node 74425150800 (.leaf 74387804400) .empty) (.leaf 74622948400)) (.node 74726411760 (.leaf 74687613000) (.leaf 74784609900))) (.node 75120368400 (.node 75036801840 (.leaf 75022693200) (.leaf 75075600600)) (.node 75158740800 (.leaf 75140265200) (.leaf 75191996880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76715730000 (.node 76205329200 (.node 75890374560 (.node 75780104400 (.leaf 75657582000) .empty) (.leaf 75990142800)) (.node 76322703600 (.leaf 76304228000) (.leaf 76552938000))) (.node 77015538600 (.node 76821544800 (.leaf 76753076400) (.leaf 76967040150)) (.node 77112535500 (.leaf 77054337360) (.leaf 77209532400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75347191920 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74225012400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 77985507600 (.node 77486666400 (.node 77448294000 (.node 77403526200 (.leaf 77364727440) .empty) (.leaf 77468190800)) (.node 77675117520 (.leaf 77519922480) (.leaf 77726849200))) (.node 78880863600 (.node 78533254800 (.leaf 78318068400) (.leaf 78650629200)) (.node 79210731600 (.leaf 79149470400) (.leaf 79294965750))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 80313433200 (.node 79796116400 (.node 79537458000 (.node 79440461100 (.leaf 79382262960) .empty) (.leaf 79678544400)) (.node 80003043120 (.leaf 79847848080) (.leaf 80054774800))) (.node 80978554800 (.node 80662622040 (.leaf 80645994000) (.leaf 80861180400)) (.node 81477396000 (.leaf 81208789200) (.leaf 81538657200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79343464200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82382700400 (.node 82006470000 (.node 81768386700 (.node 81710188560 (.leaf 81671389800) .empty) (.leaf 81865383600)) (.node 82175773680 (.leaf 82124042000) (.leaf 82330968720))) (.node 83306480400 (.node 82973919600 (.leaf 82641358800) (.leaf 83189106000)) (.node 83805321600 (.leaf 83536714800) (.leaf 83950816950))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85434869520 (.node 84503699280 (.node 84334395600 (.node 84193309200 (.leaf 84096312300) .empty) (.leaf 84451967600)) (.node 84969284400 (.leaf 84658894320) (.leaf 85301845200))) (.node 85842256500 (.node 85604173200 (.leaf 85486601200) (.leaf 85634406000)) (.node 85939253400 (.leaf 85864640400) (.leaf 86133247200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 83999315400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81622891350 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77350618800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 70366842000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 26771144400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 5 25607181600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 31426995600 =
      [0, 0, 2327925600, 2327925600, 4655851200, 4655851200, 6983776800, 32590958400, 32590958400, 41902660800, 41902660800, 51214363200, 51214363200, 60526065600, 60526065600, 74493619200, 74493619200, 76821544800, 76821544800, 97772875200, 97772875200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 5 31426995600 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 5 20 phases = true := by
  decide +kernel

theorem exactSample_47_5 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 5 (by decide) 25607181600 31426995600 phases ?_ phasesBound witnessGap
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
