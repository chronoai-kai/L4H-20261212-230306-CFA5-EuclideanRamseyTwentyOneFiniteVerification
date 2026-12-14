import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 423259200 (.node 290990700 (.node 211629600 (.leaf 0) (.leaf 273873600)) (.node 410810400 (.leaf 332560800) .empty)) (.node 537213600 (.node 465585120 (.leaf 436486050) .empty) (.node 581981400 (.leaf 547747200) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1330243200 (.node 1163962800 (.node 931170240 (.leaf 684684000) (.leaf 997682400)) (.node 1309458150 (.leaf 1253498400) .empty)) (.node 1481407200 (.node 1454953500 (.leaf 1396755360) .empty) (.node 1662804000 (.leaf 1629547920) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 665121600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2327925600 (.node 1969783200 (.node 1745944200 (.leaf 1715313600) (.leaf 1862340480)) (.node 2095133040 (.leaf 1995364800) .empty)) (.node 5023418400 (.node 4834922400 (.leaf 4822131600) .empty) (.node 5237832600 (.leaf 5121436320) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5925628800 (.node 5587021440 (.node 5470625160 (.leaf 5372136000) (.leaf 5487253200)) (.node 5819814000 (.leaf 5713999200) .empty)) (.node 6088420800 (.node 6052606560 (.leaf 5986094400) .empty) (.node 6137258400 (.leaf 6110804700) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5320972800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1693036800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6817496400 (.node 6518191680 (.node 6256300050 (.leaf 6248642400) (.leaf 6401795400)) (.node 6804705600 (.leaf 6651216000) .empty)) (.node 7274767500 (.node 7195406400 (.leaf 6983776800) .empty) (.node 7449361920 (.leaf 7407036000) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7914947040 (.node 7668460800 (.node 7565758200 (.leaf 7520990400) (.leaf 7648898400)) (.node 7805397600 (.leaf 7682154480) .empty)) (.node 8147739600 (.node 8079271200 (.leaf 7942334400) .empty) (.node 8293234950 (.leaf 8237275200) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7482618000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8812861200 (.node 8613324720 (.node 8380532160 (.leaf 8331523200) (.leaf 8438730300)) (.node 8729721000 (.leaf 8676813600) .empty)) (.node 8953560000 (.node 8888443200 (.leaf 8846117280) .empty) (.node 9020711700 (.leaf 8979141600) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9669844800 (.node 9544494960 (.node 9311702400 (.leaf 9166207050) (.leaf 9490773600)) (.node 9644263200 (.leaf 9556747200) .empty)) (.node 9946591200 (.node 9893683800 (.leaf 9777287520) .empty) (.node 10158220800 (.leaf 9976824000) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9078909840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8314020000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6152374800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10708457760 (.node 10369850400 (.node 10242872640 (.leaf 10207058400) (.leaf 10309384800)) (.node 10641945600 (.leaf 10475665200) .empty)) (.node 11057646600 (.node 10974506400 (.leaf 10923343200) .empty) (.node 11203141950 (.leaf 11174042880) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11776564800 (.node 11502691200 (.node 11365754400 (.leaf 11348637300) (.leaf 11427998400)) (.node 11756024280 (.leaf 11639628000) .empty)) (.node 11972188800 (.node 11930618700 (.leaf 11851257600) .empty) (.node 12105213120 (.leaf 12076114050) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11307067200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12909405600 (.node 12637310400 (.node 12355912800 (.leaf 12304749600) (.leaf 12570798240)) (.node 12864852000 (.leaf 12803590800) .empty)) (.node 13072197600 (.node 13036383360 (.leaf 12969871200) .empty) (.node 13121035200 (.leaf 13094581500) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 13967553600 (.node 13734761040 (.node 13501968480 (.leaf 13385572200) (.leaf 13634992800)) (.node 13801273200 (.leaf 13788482400) .empty)) (.node 14258544300 (.node 14200346160 (.leaf 14113048950) .empty) (.node 14325696000 (.leaf 14300114400) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13302432000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12221609400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 14898723840 (.node 14549535000 (.node 14466394800 (.leaf 14433138720) (.leaf 14504767200)) (.node 14665931280 (.leaf 14602442400) .empty)) (.node 15041980800 (.node 14965236000 (.leaf 14947732800) .empty) (.node 15131516400 (.leaf 15063048000) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15713497800 (.node 15597101520 (.node 15364308960 (.leaf 15336921600) (.leaf 15473858400)) (.node 15660590400 (.leaf 15630357600) .empty)) (.node 15829894080 (.node 15796638000 (.leaf 15758265600) .empty) (.node 15962918400 (.leaf 15872220000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 15199984800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 16474550400 (.node 16172956800 (.node 16083849600 (.leaf 16062686640) (.leaf 16149983850)) (.node 16461759600 (.leaf 16295479200) .empty)) (.node 16877460600 (.node 16761064320 (.leaf 16628040000) .empty) (.node 17126881200 (.leaf 17022955950) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 17459442000 (.node 17226649440 (.node 17190835200 (.leaf 17168451300) .empty) (.node 17353627200 (.leaf 17293161600) .empty)) (.node 17792002800 (.node 17692234560 (.leaf 17565256800) .empty) (.node 17958283200 (.leaf 17907120000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 17141997600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 16004488500 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14390812800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10184674500 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 18897278400 (.node 18623404800 (.node 18255837600 (.leaf 18157819680) (.leaf 18290844000)) (.node 18835034400 (.leaf 18760341600) .empty)) (.node 19034215200 (.node 18955965600 (.leaf 18914395500) .empty) (.node 19088989920 (.leaf 19059890850) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 19621087200 (.node 19339689600 (.node 19205386200 (.leaf 19171152000) (.leaf 19288526400)) (.node 19554575040 (.leaf 19481061600) .empty)) (.node 19932862950 (.node 19876903200 (.leaf 19787367600) .empty) (.node 20020160160 (.leaf 19953648000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 19160618400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 20593188000 (.node 20316441600 (.node 20252952720 (.leaf 20104812000) (.leaf 20286208800)) (.node 20485745280 (.leaf 20369349000) .empty)) (.node 20951330400 (.node 20718537840 (.leaf 20618769600) .empty) (.node 21283891200 (.leaf 21184122960) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 21649708080 (.node 21563942400 (.node 21416915520 (.leaf 21374589600) (.leaf 21533311800)) (.node 21616452000 (.leaf 21586219200) .empty)) (.node 21882500640 (.node 21824302500 (.leaf 21797848800) .empty) (.node 21969797850 (.leaf 21949012800) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 21309472800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 20078358300 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 22697274600 (.node 22457635200 (.node 22281573600 (.leaf 22115293200) (.leaf 22348085760)) (.node 22614134400 (.leaf 22594572000) .empty)) (.node 22780414800 (.node 22742042400 (.leaf 22731508800) .empty) (.node 22813670880 (.leaf 22789166400) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 23744841120 (.node 23279256000 (.node 22988265300 (.leaf 22868445600) (.leaf 23067626400)) (.node 23458327200 (.leaf 23445536400) .empty)) (.node 23995540800 (.node 23944377600 (.leaf 23861237400) .empty) (.node 24110658000 (.leaf 24006732750) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 22855996800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 24609499200 (.node 24337404000 (.node 24210426240 (.leaf 24174612000) (.leaf 24326822520)) (.node 24549033600 (.leaf 24443218800) .empty)) (.node 24734209500 (.node 24711825600 (.leaf 24676011360) .empty) (.node 24872047200 (.leaf 24775779600) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 25818811200 (.node 25428110400 (.node 25025200200 (.leaf 24942060000) (.leaf 25141596480)) (.node 25607181600 (.leaf 25440901200) .empty)) (.node 26072766720 (.node 26030440800 (.leaf 25898172300) .empty) (.node 26106022800 (.leaf 26097271200) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 24879704850 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 24152228100 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 22025757600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 26538351840 (.node 26291865600 (.node 26189163000 (.leaf 26154928800) (.leaf 26272303200)) (.node 26428802400 (.leaf 26305559280) .empty)) (.node 26860680000 (.node 26771144400 (.leaf 26565739200) .empty) (.node 26937424800 (.leaf 26916639750) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 27469522080 (.node 27269985600 (.node 27088588800 (.leaf 27062135100) (.leaf 27236729520)) (.node 27353125800 (.leaf 27300218400) .empty)) (.node 27602546400 (.node 27576964800 (.leaf 27511848000) .empty) (.node 27702314640 (.leaf 27644116500) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 27003936960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 28517088600 (.node 28267668000 (.node 28167899760 (.leaf 27935107200) (.leaf 28180152000)) (.node 28400692320 (.leaf 28293249600) .empty)) (.node 28633484880 (.node 28600228800 (.leaf 28569996000) .empty) (.node 28808079300 (.leaf 28781625600) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 29331862560 (.node 29009534400 (.node 28932789600 (.leaf 28866277440) (.leaf 28993255200)) (.node 29265350400 (.leaf 29099070000) .empty)) (.node 29597911200 (.node 29546748000 (.leaf 29405376000) .empty) (.node 29797447680 (.leaf 29681051400) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 28830463200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 27789611850 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 30263032800 (.node 29989159200 (.node 29930472000 (.leaf 29852222400) (.leaf 29972042100)) (.node 30126096000 (.leaf 30051403200) .empty)) (.node 30728617920 (.node 30612221640 (.leaf 30595593600) .empty) (.node 30928154400 (.leaf 30845014200) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 31659788160 (.node 31488256800 (.node 31260715200 (.leaf 31194203040) (.leaf 31426995600)) (.node 31593276000 (.leaf 31532810400) .empty)) (.node 31744440000 (.node 31717986300 (.leaf 31695602400) .empty) (.node 31863481650 (.leaf 31759556400) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 30979317600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 32736453750 (.node 32424678000 (.node 32258397600 (.leaf 32125373280) (.leaf 32411887200)) (.node 32713480800 (.leaf 32590958400) .empty)) (.node 32881949100 (.node 32823750960 (.leaf 32802588000) .empty) (.node 33014217600 (.leaf 32923519200) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 33522128640 (.node 33172939800 (.node 33128172000 (.leaf 33089799600) .empty) (.node 33289336080 (.leaf 33225847200) .empty)) (.node 33665385600 (.node 33588640800 (.leaf 33549516000) .empty) (.node 33754921200 (.leaf 33686452800) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 33056543520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 32008977000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 29826546750 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 26144395200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 18041423400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 27 40 13967553600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (40 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 2327925600, 2327925600, 2327925600, 2327925600, 2327925600, 6983776800, 6983776800, 20951330400, 20951330400, 23279256000, 23279256000, 27935107200, 27935107200, 34918884000, 34918884000, 41902660800, 41902660800, 55870214400, 55870214400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 40 11639628000 = 13967553600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 27 40 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 27 40 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 27 40 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 27 40 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 27 40 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 27 40 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 27 40 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 27 40 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 27 40 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 27 40 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 27 40 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 27 40 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 27 40 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 27 40 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 27 40 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 27 40 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 27 40 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 27 40 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 27 40 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 27 40 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 27 40 20 phases = true := by
  decide +kernel

theorem exactSample_27_40 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((40 : ℕ) : ℝ)/10) =
      ((13967553600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 27 40 (by decide) 13967553600 11639628000 phases ?_ phasesBound witnessGap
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
