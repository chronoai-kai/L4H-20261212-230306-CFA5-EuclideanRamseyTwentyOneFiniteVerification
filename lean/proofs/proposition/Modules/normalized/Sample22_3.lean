import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 299304720 (.node 178017840 (.node 133024320 (.leaf 0) (.leaf 155195040)) (.node 232792560 (.leaf 208288080) (.leaf 258658400))) (.node 465585120 (.node 387987600 (.leaf 310390080) (.leaf 397116720)) (.node 665121600 (.leaf 640179540) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1092334320 (.node 931170240 (.node 841634640 (.leaf 814773960) (.leaf 905304400)) (.node 1030938480 (.leaf 1008767760) (.leaf 1047566520))) (.node 1343034000 (.node 1163962800 (.leaf 1112231120) (.leaf 1197218880)) (.node 1396755360 (.leaf 1363499280) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 698377680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1793872080 (.node 1655413760 (.node 1551950400 (.leaf 1529779680) (.leaf 1629547920)) (.node 1707145440 (.leaf 1696060080) (.leaf 1784742960))) (.node 2061876960 (.node 2012970960 (.leaf 1862340480) (.leaf 2036934900)) (.node 2238390000 (.leaf 2095133040) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2739789360 (.node 2444321880 (.node 2405523120 (.leaf 2327925600) (.leaf 2427693840)) (.node 2508986480 (.leaf 2489089680) (.leaf 2560718160))) (.node 2926535040 (.node 2793510720 (.leaf 2760254640) (.leaf 2903780880)) (.node 3026303280 (.leaf 2948705760) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2302059760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1507025520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3491888400 (.node 3259095840 (.node 3181498320 (.leaf 3103900800) (.leaf 3190627440)) (.node 3433690260 (.leaf 3409726320) (.leaf 3458632320))) (.node 3791193120 (.node 3698815120 (.leaf 3635145360) (.leaf 3724680960)) (.node 3841077240 (.leaf 3802278480) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4423058640 (.node 4190266080 (.node 3957473520 (.leaf 3905741840) (.leaf 4157010000)) (.node 4323290400 (.leaf 4202518320) (.leaf 4345461120))) (.node 4578253680 (.node 4500656160 (.leaf 4489570800) (.leaf 4552387840)) (.node 4781201040 (.leaf 4655851200) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3885845040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5187948480 (.node 5025580560 (.node 4855387680 (.leaf 4830445620) (.leaf 4888643760)) (.node 5095570480 (.leaf 5031900720) (.leaf 5121436320))) (.node 5302497200 (.node 5237832600 (.leaf 5199033840) (.leaf 5282600400)) (.node 5553765360 (.leaf 5354228880) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5975009040 (.node 5819814000 (.node 5645219580 (.leaf 5599273680) (.leaf 5720045760)) (.node 5897411520 (.leaf 5886326160) (.leaf 5949143200))) (.node 6218886960 (.node 6177956400 (.leaf 6052606560) (.leaf 6203237040)) (.node 6422335920 (.leaf 6285399120) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5587021440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4806481680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3092815440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 6750984240 (.node 6595789200 (.node 6518191680 (.leaf 6440594160) (.leaf 6584703840)) (.node 6679355760 (.leaf 6634587960) (.leaf 6699252560))) (.node 6983776800 (.node 6898011120 (.leaf 6802715920) (.leaf 6950520720)) (.node 7116801120 (.leaf 7041974940) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 7615642320 (.node 7371764400 (.node 7294166880 (.leaf 7283081520) (.leaf 7345898560)) (.node 7449361920 (.leaf 7397630240) (.leaf 7574711760))) (.node 7837349520 (.node 7819091280 (.leaf 7682154480) (.leaf 7825411440)) (.node 7981459200 (.leaf 7914947040) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7216569360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 8347276080 (.node 8147739600 (.node 8038190160 (.leaf 8031343320) (.leaf 8096007920)) (.node 8294766480 (.leaf 8199471280) (.leaf 8302934640))) (.node 8613324720 (.node 8438730300 (.leaf 8380532160) (.leaf 8513556480)) (.node 8690922240 (.leaf 8679836880) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 9222166800 (.node 8971467120 (.node 8794385600 (.leaf 8768519760) (.leaf 8846117280)) (.node 9078909840 (.leaf 9012397680) (.leaf 9215846640))) (.node 9389299920 (.node 9311702400 (.leaf 9234104880) (.leaf 9378214560)) (.node 9434945520 (.leaf 9428098680) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 8720767440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 7992544560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 9835485660 (.node 9660891240 (.node 9593503920 (.leaf 9544494960) (.leaf 9596226640)) (.node 9744031440 (.leaf 9699690000) (.leaf 9777287520))) (.node 10087677600 (.node 10010080080 (.leaf 9854885040) (.leaf 10076592240)) (.node 10165275120 (.leaf 10117522800) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 10630860240 (.node 10398067680 (.node 10320470160 (.leaf 10242872640) (.leaf 10368222480)) (.node 10475665200 (.leaf 10409153040) (.leaf 10618922160))) (.node 10824854040 (.node 10774969920 (.leaf 10708457760) (.leaf 10786055280)) (.node 10889518640 (.leaf 10831700880) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 10191140960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 11232241020 (.node 11057646600 (.node 10992982000 (.leaf 10990259280) (.leaf 11050799760)) (.node 11107530720 (.leaf 11096445360) (.leaf 11174042880))) (.node 11484432960 (.node 11406835440 (.leaf 11251640400) (.leaf 11473347600)) (.node 11562030480 (.leaf 11514278160) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23667243600 (.node 23512048560 (.node 23332977360 (.leaf 23312512080) (.leaf 23478792480)) (.node 23628444840 (.leaf 23583677040) (.leaf 23645072880))) (.node 23874170320 (.node 23770706960 (.leaf 23744841120) (.leaf 23861237400)) (.node 24010889760 (.leaf 23977633680) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 11639628000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 10941250320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 9492763280 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6428656080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 24467723280 (.node 24365621280 (.node 24278894640 (.leaf 24210426240) (.leaf 24288023760)) (.node 24417352960 (.leaf 24376706640) (.leaf 24443218800))) (.node 24520816320 (.node 24479033040 (.leaf 24469084640) (.leaf 24497993520)) (.node 24709267440 (.leaf 24676011360) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25141596480 (.node 24980432400 (.node 24875547840 (.leaf 24850605780) (.leaf 24908803920)) (.node 25041828240 (.leaf 25025200200) (.leaf 25063998960))) (.node 25374389040 (.node 25257992760 (.leaf 25167462320) (.leaf 25270925680)) (.node 25607181600 (.leaf 25407645120) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 24729732720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 25917571680 (.node 25839974160 (.node 25762376640 (.leaf 25740205920) (.leaf 25766460720)) (.node 25875788400 (.leaf 25865840000) (.leaf 25894748880))) (.node 26126488080 (.node 26106022800 (.leaf 26072766720) (.leaf 26113847760)) (.node 26272303200 (.leaf 26247361140) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 26667681040 (.node 26460754320 (.node 26421955560 (.leaf 26377187760) (.leaf 26438583600)) (.node 26564217680 (.leaf 26538351840) (.leaf 26654748120))) (.node 27003936960 (.node 26804400480 (.leaf 26771144400) (.leaf 26926339440)) (.node 27136961280 (.leaf 27081534480) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 26305559280 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 25684779120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 27469522080 (.node 27272543760 (.node 27236729520 (.leaf 27163216080) (.leaf 27262595360)) (.node 27314327040 (.leaf 27291504240) (.leaf 27391924560))) (.node 27644116500 (.node 27510603120 (.leaf 27502778160) (.leaf 27523243440)) (.node 27702314640 (.leaf 27669058560) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 28400692320 (.node 28051503480 (.node 27935107200 (.leaf 27857509680) (.leaf 27960973040)) (.node 28167899760 (.leaf 28064436400) (.leaf 28323094800))) (.node 28555887360 (.node 28461953520 (.leaf 28418599440) (.leaf 28533716640)) (.node 28669299120 (.leaf 28633484880) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 27835338960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 29099070000 (.node 28907358480 (.node 28866277440 (.leaf 28788679920) (.leaf 28899533520)) (.node 29040871860 (.leaf 28919998800) (.leaf 29065813920))) (.node 29331862560 (.node 29232094320 (.leaf 29126457360) (.leaf 29254265040)) (.node 29398374720 (.leaf 29357728400) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 29952642720 (.node 29797447680 (.node 29564655120 (.leaf 29461191760) (.leaf 29719850160)) (.node 29858708880 (.leaf 29815354800) (.leaf 29930472000))) (.node 30159569440 (.node 30066054480 (.leaf 30030240240) (.leaf 30107837760)) (.node 30263032800 (.leaf 30185435280) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 29448258840 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 28711082400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 27159132000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 30628849680 (.node 30437627220 (.node 30316754160 (.leaf 30304113840) (.leaf 30340630320)) (.node 30495825360 (.leaf 30462569280) (.leaf 30523212720))) (.node 30795130080 (.node 30728617920 (.leaf 30651020400) (.leaf 30754483760)) (.node 30857947120 (.leaf 30845014200) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 31462809840 (.node 31212110160 (.node 31157446320 (.leaf 31116605520) (.leaf 31194203040)) (.node 31327227360 (.leaf 31252401180) (.leaf 31426995600))) (.node 31659788160 (.node 31556324800 (.leaf 31504593120) (.leaf 31582190640)) (.node 31737385680 (.leaf 31693044240) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 30961410480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 32241769560 (.node 32125373280 (.node 32025605040 (.leaf 31919968080) (.leaf 32047775760)) (.node 32151239120 (.leaf 32139066960) (.leaf 32191885440))) (.node 32554201680 (.node 32358165840 (.leaf 32254702480) (.leaf 32513360880)) (.node 32608865520 (.leaf 32590958400) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 33056543520 (.node 32901348480 (.node 32823750960 (.leaf 32723982720) (.leaf 32859565200)) (.node 32978946000 (.leaf 32953080160) (.leaf 33004811840))) (.node 33422360400 (.node 33289336080 (.leaf 33134141040) (.leaf 33316723440)) (.node 33535822320 (.leaf 33522128640) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 32649156540 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 31892580720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 34005620880 (.node 33754921200 (.node 33638524920 (.leaf 33588640800) (.leaf 33651457840)) (.node 33910116240 (.leaf 33852939120) (.leaf 33987713760))) (.node 34256320560 (.node 34120738080 (.leaf 34045911900) (.leaf 34220506320)) (.node 34375701360 (.leaf 34298103840) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 35035280280 (.node 34819115760 (.node 34530896400 (.leaf 34453298880) (.leaf 34686091440)) (.node 34932577680 (.leaf 34918884000) (.leaf 34985396160))) (.node 35255139920 (.node 35151676560 (.leaf 35048213200) (.leaf 35249694480)) (.node 35384469120 (.leaf 35268072840) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 34401567200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 35927651760 (.node 35694859200 (.node 35484237360 (.leaf 35442667260) (.leaf 35617261680)) (.node 35798322560 (.leaf 35772456720) (.leaf 35850054240))) (.node 36297732240 (.node 36082846800 (.leaf 36005249280) (.leaf 36215871120)) (.node 36329333040 (.leaf 36315639360) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 36799131600 (.node 36651895280 (.node 36444968560 (.leaf 36432035640) (.leaf 36548431920)) (.node 36714712320 (.leaf 36664828200) (.leaf 36781224480))) (.node 37091614560 (.node 36880992720 (.leaf 36839422620) (.leaf 37014017040)) (.node 37246809600 (.leaf 37169212080) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 36382151520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 35402376240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 33547994480 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 30296288880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24035831820 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 22 3 11174042880) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (22 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 8846117280 =
      [0, 4655851200, 4655851200, 6285399120, 6285399120, 17459442000, 17459442000, 18390612240, 23046463440, 23046463440, 24210426240, 24210426240, 30728617920, 38177979840, 38177979840, 40738698000, 40738698000, 41669868240, 46558512000, 46558512000, 49352022720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 22 3 8846117280 = 11174042880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 22 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 22 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 22 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 22 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 22 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 22 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 22 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 22 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 22 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 22 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 22 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 22 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 22 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 22 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 22 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 22 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 22 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 22 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 22 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 22 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 22 3 20 phases = true := by
  decide +kernel

theorem exactSample_22_3 :
    ramseyMaxGap ((22 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((11174042880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 22 3 (by decide) 11174042880 8846117280 phases ?_ phasesBound witnessGap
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
