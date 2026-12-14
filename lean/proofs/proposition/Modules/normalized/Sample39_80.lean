import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 465585120 (.node 290990700 (.leaf 0) (.leaf 332560800)) (.node 581981400 (.leaf 498841200) (.leaf 634888800))) (.node 997682400 (.node 775975200 (.leaf 735134400) (.leaf 846518400)) (.node 1163962800 (.leaf 1058148000) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1745944200 (.node 1481407200 (.node 1330243200 (.leaf 1309458150) (.leaf 1396755360)) (.node 1629547920 (.leaf 1551950400) .empty)) (.node 2161645200 (.node 1995364800 (.leaf 1862340480) (.leaf 2036934900)) (.node 2560718160 (.leaf 2327925600) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1269777600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3491888400 (.node 2993047200 (.node 2764411650 (.leaf 2715913200) (.leaf 2793510720)) (.node 3259095840 (.leaf 3103900800) .empty)) (.node 3834230400 (.node 3724680960 (.leaf 3658168800) (.leaf 3782879100)) (.node 3971167200 (.leaf 3879876000) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4510355850 (.node 4306662360 (.node 4190266080 (.leaf 4108104000) (.leaf 4245040800)) (.node 4423058640 (.leaf 4323290400) .empty)) (.node 5079110400 (.node 4655851200 (.leaf 4533328800) (.leaf 4867480800)) (.node 5154692400 (.leaf 5121436320) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4073869800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2660486400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5587021440 (.node 5502369600 (.node 5320972800 (.leaf 5290740000) (.leaf 5431826400)) (.node 5528823300 (.leaf 5513508000) .empty)) (.node 6207801600 (.node 5986094400 (.leaf 5819814000) (.leaf 6052606560)) (.node 6401795400 (.leaf 6318655200) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7711253550 (.node 7449361920 (.node 6817496400 (.leaf 6692786100) (.leaf 6983776800)) (.node 7648898400 (.leaf 7565758200) .empty)) (.node 8147739600 (.node 7914947040 (.leaf 7759752000) (.leaf 7981459200)) (.node 8438730300 (.leaf 8380532160) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6518191680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9100072800 (.node 8846117280 (.node 8646580800 (.leaf 8535727200) (.leaf 8729721000)) (.node 8923714800 (.leaf 8888443200) .empty)) (.node 9523332000 (.node 9311702400 (.leaf 9174765600) (.leaf 9448639200)) (.node 9734961600 (.leaf 9585576000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10475665200 (.node 10184674500 (.node 10087677600 (.leaf 9893683800) (.leaf 10143104400)) (.node 10291881600 (.leaf 10242872640) .empty)) (.node 10974506400 (.node 10863652800 (.leaf 10708457760) (.leaf 10912151250)) (.node 11174042880 (.leaf 11057646600) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9777287520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8480300400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5237832600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12570798240 (.node 12221609400 (.node 11930618700 (.leaf 11805908400) (.leaf 12105213120)) (.node 12415603200 (.leaf 12304749600) .empty)) (.node 12909405600 (.node 12658095450 (.leaf 12637310400) (.leaf 12803590800)) (.node 13121035200 (.leaf 13036383360) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13544294400 (.node 13385572200 (.node 13302432000 (.leaf 13269175920) (.leaf 13332664800)) (.node 13501968480 (.leaf 13468712400) .empty)) (.node 14113048950 (.node 13967553600 (.leaf 13755924000) (.leaf 14090076000)) (.node 14300114400 (.leaf 14200346160) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13191578400 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14898723840 (.node 14743528800 (.node 14549535000 (.leaf 14515300800) (.leaf 14652237600)) (.node 14840525700 (.leaf 14789174400) .empty)) (.node 15131516400 (.node 14965236000 (.leaf 14926111200) (.leaf 15070255200)) (.node 15519504000 (.leaf 15364308960) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16295479200 (.node 15907491600 (.node 15829894080 (.leaf 15713497800) (.leaf 15858993150)) (.node 16062686640 (.leaf 15962918400) .empty)) (.node 16993856880 (.node 16628040000 (.leaf 16586469900) (.leaf 16877460600)) (.node 17141997600 (.leaf 17071454400) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15630357600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14433138720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 17847429600 (.node 17565256800 (.node 17353627200 (.leaf 17293161600) (.leaf 17459442000)) (.node 17776886400 (.leaf 17625722400) .empty)) (.node 18124563600 (.node 17988516000 (.leaf 17925027120) (.leaf 18041423400)) (.node 18332414100 (.leaf 18290844000) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 19288526400 (.node 19011392400 (.node 18868449600 (.leaf 18856197360) (.leaf 18955965600)) (.node 19205386200 (.leaf 19059890850) .empty)) (.node 19848628800 (.node 19554575040 (.leaf 19399380000) (.leaf 19787367600)) (.node 19953648000 (.leaf 19855836000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 18623404800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 20485745280 (.node 20175355200 (.node 20078358300 (.leaf 20020160160) (.leaf 20129709600)) (.node 20369349000 (.leaf 20266646400) .empty)) (.node 21162960000 (.node 20718537840 (.leaf 20618769600) (.leaf 20951330400)) (.node 21374589600 (.leaf 21242321100) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 21797848800 (.node 21616452000 (.node 21533311800 (.leaf 21450171600) (.leaf 21586219200)) (.node 21727305600 (.leaf 21649708080) .empty)) (.node 22260788550 (.node 22009478400 (.leaf 21882500640) (.leaf 22115293200)) (.node 22348085760 (.leaf 22281573600) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 21416915520 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 19992772800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17226649440 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11639628000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 23279256000 (.node 22813670880 (.node 22580878320 (.leaf 22503280800) (.leaf 22697274600)) (.node 22988265300 (.leaf 22891268400) (.leaf 23112975600))) (.node 24006732750 (.node 23744841120 (.leaf 23646823200) (.leaf 23944377600)) (.node 24210426240 (.leaf 24055231200) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25025200200 (.node 24734209500 (.node 24627002400 (.leaf 24609499200) (.leaf 24676011360)) (.node 24831206400 (.leaf 24775779600) .empty)) (.node 25333308000 (.node 25196371200 (.leaf 25141596480) (.leaf 25274620800)) (.node 25461686250 (.leaf 25395552000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 24443218800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 26242070400 (.node 26030440800 (.node 25818811200 (.leaf 25607181600) (.leaf 25995169200)) (.node 26189163000 (.leaf 26072766720) .empty)) (.node 26480153700 (.node 26383156800 (.leaf 26272303200) (.leaf 26438583600)) (.node 26771144400 (.leaf 26538351840) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 27935107200 (.node 27269985600 (.node 27159132000 (.leaf 27003936960) (.leaf 27207630450)) (.node 27469522080 (.leaf 27353125800) .empty)) (.node 28425196800 (.node 28226097900 (.leaf 28101387600) (.leaf 28400692320)) (.node 28600228800 (.leaf 28517088600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 26937424800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 25470244800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 29416514400 (.node 29331862560 (.node 28932789600 (.leaf 28866277440) (.leaf 29099070000)) (.node 29405376000 (.leaf 29390060700) .empty)) (.node 29681051400 (.node 29597911200 (.leaf 29487057600) (.leaf 29628144000)) (.node 29839773600 (.leaf 29797447680) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 30810780000 (.node 30595593600 (.node 30408528150 (.leaf 30263032800) (.leaf 30536906400)) (.node 30728617920 (.leaf 30673843200) .empty)) (.node 31094434800 (.node 30947716800 (.leaf 30845014200) (.leaf 31039008000)) (.node 31194203040 (.leaf 31136004900) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 30051403200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 32258397600 (.node 31814983200 (.node 31543391880 (.leaf 31426995600) (.leaf 31659788160)) (.node 32125373280 (.leaf 31925836800) .empty)) (.node 32881949100 (.node 32590958400 (.leaf 32358165840) (.leaf 32757238800)) (.node 32978946000 (.leaf 32923519200) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 33609425850 (.node 33366933600 (.node 33203570400 (.leaf 33172939800) (.leaf 33289336080)) (.node 33588640800 (.leaf 33522128640) .empty)) (.node 33921201600 (.node 33754921200 (.leaf 33649106400) (.leaf 33860736000)) (.node 34072365600 (.leaf 33987713760) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 33056543520 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 31260715200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 28711082400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 34495624800 (.node 34336902600 (.node 34220506320 (.leaf 34183749600) (.leaf 34283995200)) (.node 34453298880 (.leaf 34420042800) .empty)) (.node 35151676560 (.node 34627893300 (.leaf 34586323200) (.leaf 34918884000)) (.node 35355370050 (.leaf 35251444800) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 72410738400 (.node 36014378400 (.node 35694859200 (.leaf 35500865400) (.leaf 35877441600)) (.node 72398486160 (.leaf 36082846800) .empty)) (.node 72830815200 (.node 72602179650 (.leaf 72498254400) (.leaf 72747675000)) (.node 73096863840 (.leaf 72941668800) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 35384469120 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 73717644000 (.node 73535061600 (.node 73398124800 (.leaf 73329656400) (.leaf 73495936800)) (.node 73671998400 (.leaf 73620647100) .empty)) (.node 74260826640 (.node 74028034080 (.leaf 73911637800) (.leaf 74161058400)) (.node 74784609900 (.leaf 74493619200) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 75340137600 (.node 75128508000 (.node 74992460400 (.leaf 74959204320) (.leaf 75075600600)) (.node 75269594400 (.leaf 75191996880) .empty)) (.node 75763396800 (.node 75551767200 (.leaf 75424789440) (.leaf 75657582000)) (.node 75823862400 (.leaf 75803077350) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 74916878400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 73261188000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 76488984000 (.node 76239563400 (.node 76123167120 (.leaf 76045569600) (.leaf 76208932800)) (.node 76433557200 (.leaf 76355959680) .empty)) (.node 76937941080 (.node 76655264400 (.leaf 76530554100) (.leaf 76821544800)) (.node 77154105600 (.leaf 77054337360) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 78218300160 (.node 77752715040 (.node 77486666400 (.leaf 77287129920) (.leaf 77597520000)) (.node 78151788000 (.leaf 77985507600) .empty)) (.node 78567489000 (.node 78318068400 (.leaf 78276498300) (.leaf 78373495200)) (.node 78683885280 (.leaf 78601723200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 77189112000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 79361100000 (.node 79003975050 (.node 78875596800 (.leaf 78816909600) (.leaf 78937840800)) (.node 79149470400 (.leaf 79012533600) .empty)) (.node 79731451800 (.node 79572729600 (.leaf 79537458000) (.leaf 79615055520)) (.node 79814592000 (.leaf 79784359200) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 80701420800 (.node 80313433200 (.node 80022442500 (.leaf 79980872400) (.leaf 80080640640)) (.node 80546225760 (.leaf 80479713600) .empty)) (.node 80987306400 (.node 80812274400 (.leaf 80749919250) (.leaf 80895414600)) (.node 81477396000 (.leaf 81011810880) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 79925445600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 78738660000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 75890374560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 34142908800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 22464482040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 39 80 20951330400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (80 * (maximumGapScale / 10) : ℕ) 4655851200 =
      [0, 0, 6983776800, 6983776800, 6983776800, 27935107200, 41902660800, 46558512000, 53542288800, 55870214400, 55870214400, 55870214400, 60526065600, 60526065600, 67509842400, 76821544800, 76821544800, 83805321600, 83805321600, 88461172800, 88461172800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 80 4655851200 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 39 80 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 39 80 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 39 80 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 39 80 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 39 80 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 39 80 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 39 80 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 39 80 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 39 80 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 39 80 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 39 80 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 39 80 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 39 80 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 39 80 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 39 80 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 39 80 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 39 80 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 39 80 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 39 80 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 39 80 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 39 80 20 phases = true := by
  decide +kernel

theorem exactSample_39_80 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((80 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 39 80 (by decide) 20951330400 4655851200 phases ?_ phasesBound witnessGap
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
