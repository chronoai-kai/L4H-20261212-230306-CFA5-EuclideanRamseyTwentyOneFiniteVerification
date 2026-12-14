import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 775975200 (.node 428828400 (.node 268606800 (.node 166280400 (.leaf 105814800) .empty) (.leaf 332560800)) (.node 517316800 (.leaf 465585120) (.leaf 753152400))) (.node 1454953500 (.node 1343034000 (.leaf 1163962800) (.leaf 1422621200)) (.node 1522105200 (.leaf 1496523600) (.leaf 1551950400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2433740400 (.node 1939938000 (.node 1784742960 (.node 1745944200 (.leaf 1681279600) .empty) (.leaf 1862340480)) (.node 2010481200 (.leaf 1995364800) (.leaf 2095133040))) (.node 2793510720 (.node 2596532400 (.leaf 2494206000) (.leaf 2660486400)) (.node 2909907000 (.leaf 2845242400) (.leaf 3081078000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4112668560 (.node 3879876000 (.node 3824449200 (.node 3736933200 (.leaf 3491888400) .empty) (.leaf 3850030800)) (.node 4009205200 (.leaf 3957473520) (.leaf 4073869800))) (.node 4323290400 (.node 4190266080 (.leaf 4138534400) (.leaf 4267863600)) (.node 4423058640 (.leaf 4338406800) (.leaf 4724319600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5528823300 (.node 5184925200 (.node 4988412000 (.node 4924458000 (.leaf 4822131600) .empty) (.leaf 5121436320)) (.node 5409003600 (.leaf 5237832600) (.leaf 5431826400))) (.node 6177956400 (.node 6064858800 (.leaf 5819814000) (.leaf 6152374800)) (.node 6285399120 (.leaf 6207801600) (.leaf 6337130800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4761666000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3103900800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7150057200 (.node 6666332400 (.node 6595789200 (.node 6518191680 (.leaf 6466460000) .empty) (.leaf 6651216000)) (.node 7052245200 (.leaf 6750984240) (.leaf 7089591600))) (.node 7482618000 (.node 7316337600 (.leaf 7252383600) (.leaf 7449361920)) (.node 7565758200 (.leaf 7512850800) (.leaf 7759752000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8768519760 (.node 8505882000 (.node 8147739600 (.node 7981459200 (.leaf 7914947040) .empty) (.leaf 8480300400)) (.node 8613324720 (.leaf 8535727200) (.leaf 8665056400))) (.node 9078909840 (.node 8846117280 (.leaf 8794385600) (.leaf 8923714800)) (.node 9372963600 (.leaf 9311702400) (.leaf 9380170800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7856748900 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10184674500 (.node 9810543600 (.node 9759380400 (.node 9644263200 (.leaf 9580309200) .empty) (.leaf 9777287520)) (.node 9893683800 (.leaf 9840776400) (.leaf 10087677600))) (.node 10808226000 (.node 10309384800 (.leaf 10242872640) (.leaf 10475665200)) (.node 10863652800 (.leaf 10833807600) (.leaf 10941250320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11700889200 (.node 11251640400 (.node 11096445360 (.leaf 11023412400) (.leaf 11174042880)) (.node 11510298800 (.leaf 11406835440) (.leaf 11639628000))) (.node 12027615600 (.node 11745442800 (.leaf 11708096400) (.leaf 11972188800)) (.node 12138469200 (.leaf 12087306000) (.leaf 12168702000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10992982000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9417517200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6440594160 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13320907600 (.node 12803590800 (.node 12570798240 (.node 12512600100 (.leaf 12415603200) .empty) (.leaf 12637310400)) (.node 13161733200 (.leaf 13136151600) (.leaf 13269175920))) (.node 13734761040 (.node 13501968480 (.leaf 13351338000) (.leaf 13579566000)) (.node 13967553600 (.leaf 13838224400) (.leaf 14073368400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14898723840 (.node 14496627600 (.node 14415231600 (.node 14355541200 (.leaf 14300114400) .empty) (.leaf 14466394800)) (.node 14743528800 (.leaf 14549535000) (.leaf 14840525700))) (.node 15131516400 (.node 14965236000 (.leaf 14919886800) (.leaf 15008994000)) (.node 15489658800 (.leaf 15464077200) (.leaf 15597101520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14200346160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16683466800 (.node 16062686640 (.node 15907491600 (.node 15829894080 (.leaf 15679263600) .empty) (.leaf 16036820800)) (.node 16295479200 (.leaf 16166150000) (.leaf 16401294000))) (.node 16877460600 (.node 16794320400 (.leaf 16743157200) (.leaf 16824553200)) (.node 17226649440 (.leaf 17071454400) (.leaf 17247812400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 18157819680 (.node 17817584400 (.node 17459442000 (.node 17336919600 (.leaf 17322505200) .empty) (.leaf 17792002800)) (.node 17996655600 (.leaf 17958283200) (.leaf 18007189200))) (.node 18494075600 (.node 18364746400 (.leaf 18235417200) (.leaf 18390612240)) (.node 18914395500 (.leaf 18623404800) (.leaf 19011392400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17293161600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 15630357600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 19787367600 (.node 19554575040 (.node 19205386200 (.node 19152478800 (.leaf 19122246000) .empty) (.leaf 19399380000)) (.node 19621087200 (.leaf 19575738000) (.leaf 19650430800))) (.node 20485745280 (.node 20286208800 (.leaf 20119928400) (.leaf 20324581200)) (.node 20645024400 (.leaf 20563342800) (.leaf 20692672000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 21533311800 (.node 21339318000 (.node 20951330400 (.node 20873732880 (.leaf 20822001200) .empty) (.leaf 21242321100)) (.node 21450171600 (.leaf 21399008400) (.leaf 21480404400))) (.node 21949012800 (.node 21882500640 (.leaf 21727305600) (.leaf 21903663600)) (.node 21985964000 (.leaf 21978356400) (.leaf 22115293200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 20718537840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 23279256000 (.node 22972950000 (.node 22780414800 (.node 22652506800 (.leaf 22614134400) .empty) (.leaf 22891268400)) (.node 23149926800 (.leaf 23046463440) (.leaf 23201658480))) (.node 23621598000 (.node 23512048560 (.leaf 23408585200) (.leaf 23570246700)) (.node 23726934000 (.leaf 23667243600) (.leaf 23778097200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 24908803920 (.node 24231589200 (.node 24055231200 (.leaf 23861237400) (.leaf 24210426240)) (.node 24313889600 (.leaf 24306282000) (.leaf 24654848400))) (.node 25219194000 (.node 24980432400 (.leaf 24942060000) (.leaf 25108340400)) (.node 25477852400 (.leaf 25374389040) (.leaf 25529584080))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 23808330000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 22447854000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19071082800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12221609400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 26189163000 (.node 25995169200 (.node 25898172300 (.node 25839974160 (.leaf 25736510800) .empty) (.leaf 25949523600)) (.node 26106022800 (.leaf 26054859600) (.leaf 26136255600))) (.node 26538351840 (.node 26281054800 (.leaf 26233930800) (.leaf 26383156800)) (.node 26641815200 (.leaf 26559514800) (.leaf 26982774000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 28064436400 (.node 27805778000 (.node 27547119600 (.node 27436266000 (.leaf 27308358000) .empty) (.leaf 27702314640)) (.node 27935107200 (.leaf 27857509680) (.leaf 28012704720))) (.node 28323094800 (.node 28226097900 (.leaf 28167899760) (.leaf 28277449200)) (.node 28517088600 (.leaf 28433948400) (.leaf 28561856400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 27269985600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 29764191600 (.node 29331862560 (.node 28887440400 (.node 28866277440 (.leaf 28711082400) .empty) (.leaf 29310699600)) (.node 29636283600 (.leaf 29597911200) (.leaf 29681051400))) (.node 30133703600 (.node 29920690800 (.leaf 29875045200) (.leaf 30030240240)) (.node 30263032800 (.leaf 30185435280) (.leaf 60843510000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 61399037700 (.node 61172711600 (.node 61069248240 (.node 60991650720 (.leaf 60914053200) .empty) (.leaf 61108047000)) (.node 61302040800 (.leaf 61224443280) (.leaf 61357467600))) (.node 61510957200 (.node 61431370000 (.leaf 61416154800) (.leaf 61457235840)) (.node 61690028400 (.leaf 61523748000) (.leaf 62078016000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 60858626400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 28608980400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 63186552000 (.node 62687710800 (.node 62425162800 (.node 62388406080 (.leaf 62336674400) .empty) (.leaf 62585384400)) (.node 62853991200 (.leaf 62748176400) (.leaf 63171435600))) (.node 63500637200 (.node 63319576320 (.leaf 63241978800) (.leaf 63435972600)) (.node 63594694800 (.leaf 63552368880) (.leaf 63629966400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 64405941600 (.node 63785161440 (.node 63744080400 (.node 63726963300 (.leaf 63707563920) .empty) (.leaf 63759295600)) (.node 63851673600 (.leaf 63838882800) (.leaf 64017954000))) (.node 65076102000 (.node 64913310000 (.leaf 64716331680) (.leaf 65015636400)) (.node 65499361200 (.leaf 65181916800) (.leaf 65514477600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 63685393200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 66054888900 (.node 65922620400 (.node 65828562800 (.node 65763898200 (.leaf 65733267600) .empty) (.leaf 65880294480)) (.node 66013318800 (.leaf 65957892000) (.leaf 66035489520))) (.node 66166808400 (.node 66087221200 (.leaf 66072006000) (.leaf 66113087040)) (.node 66345879600 (.leaf 66179599200) (.leaf 67044257280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 67897830000 (.node 67715247600 (.node 67420306800 (.leaf 67343562000) (.leaf 67509842400)) (.node 67827286800 (.leaf 67742634960) (.leaf 67842403200))) (.node 68208220080 (.node 68091823800 (.leaf 68061193200) (.leaf 68156488400)) (.node 68285817600 (.leaf 68250546000) (.leaf 68341244400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67241235600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 65569904400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 62100838800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 69372182880 (.node 68494734000 (.node 68415146800 (.node 68399931600 (.leaf 68382814500) .empty) (.leaf 68441012640)) (.node 68673805200 (.leaf 68507524800) (.leaf 69172646400))) (.node 69837768000 (.node 69671487600 (.leaf 69579109600) (.leaf 69748232400)) (.node 70155212400 (.leaf 70043173200) (.leaf 70225755600))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 70835450400 (.node 70691340720 (.node 70578471600 (.node 70536145680 (.leaf 70484414000) .empty) (.leaf 70613743200)) (.node 70768938240 (.leaf 70743072400) (.leaf 70822659600))) (.node 71500572000 (.node 71001730800 (.leaf 70846535760) (.leaf 71369298000)) (.node 71907035200 (.leaf 71700108480) (.leaf 71999413200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 70419749400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 72906397200 (.node 72553681200 (.node 72456684300 (.node 72371098800 (.leaf 72165693600) .empty) (.leaf 72483138000)) (.node 72812339600 (.leaf 72747675000) (.leaf 72864071280))) (.node 73096863840 (.node 73019266320 (.leaf 72941668800) (.leaf 73070998000)) (.node 73163376000 (.leaf 73150585200) (.leaf 73174461360))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 74493619200 (.node 74028034080 (.node 73828497600 (.leaf 73697223600) (.leaf 74014340400)) (.node 74327338800 (.leaf 74234960800) (.leaf 74404083600))) (.node 74881606800 (.node 74784609900 (.leaf 74699024400) (.leaf 74811063600)) (.node 75191996880 (.leaf 75075600600) (.leaf 75234322800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 73329656400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 72076158000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 76156423200 (.node 75491301600 (.node 75424789440 (.node 75398923600 (.leaf 75347191920) .empty) (.leaf 75478510800)) (.node 75528252800 (.leaf 75502386960) (.leaf 75657582000))) (.node 76821544800 (.node 76655264400 (.leaf 76342266000) (.leaf 76732009200)) (.node 77112535500 (.leaf 77005328400) (.leaf 77209532400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 78451092720 (.node 77752715040 (.node 77597520000 (.node 77562248400 (.leaf 77519922480) .empty) (.leaf 77726849200)) (.node 77856178400 (.leaf 77830312560) (.leaf 77985507600))) (.node 79059934800 (.node 78670191600 (.leaf 78484348800) (.leaf 78983190000)) (.node 79333254000 (.leaf 79149470400) (.leaf 79440461100))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 77403526200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 80313433200 (.node 80054774800 (.node 79890174000 (.node 79847848080 (.leaf 79731451800) .empty) (.leaf 79925445600)) (.node 80158238160 (.leaf 80080640640) (.leaf 80184104000))) (.node 81387860400 (.node 80998117200 (.leaf 80812274400) (.leaf 81311115600)) (.node 81768386700 (.leaf 81477396000) (.leaf 81865383600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 82900017200 (.node 82408566240 (.node 82253371200 (.leaf 82218099600) (.leaf 82382700400)) (.node 82641358800 (.leaf 82486163760) (.leaf 82874151360))) (.node 83417334000 (.node 83140200000 (.leaf 83064618000) (.leaf 83223340200)) (.node 83715786000 (.leaf 83639041200) (.leaf 83805321600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 82059377400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 79537458000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 75269594400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 68363415120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 25607181600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 46 5 24443218800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (46 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 30263032800 =
      [0, 0, 4655851200, 4655851200, 5819814000, 5819814000, 9311702400, 33754921200, 33754921200, 41902660800, 41902660800, 52378326000, 52378326000, 61690028400, 61690028400, 74493619200, 74493619200, 75657582000, 75657582000, 97772875200, 97772875200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 46 5 30263032800 = 24443218800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 46 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 46 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 46 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 46 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 46 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 46 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 46 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 46 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 46 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 46 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 46 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 46 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 46 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 46 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 46 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 46 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 46 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 46 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 46 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 46 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 46 5 20 phases = true := by
  decide +kernel

theorem exactSample_46_5 :
    ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((24443218800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 46 5 (by decide) 24443218800 30263032800 phases ?_ phasesBound witnessGap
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
