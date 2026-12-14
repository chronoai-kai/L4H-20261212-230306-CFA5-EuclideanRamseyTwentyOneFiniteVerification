import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1551950400 (.node 1018467450 (.node 684684000 (.node 665121600 (.leaf 387987600) .empty) (.leaf 931170240)) (.node 1357956600 (.leaf 1269777600) (.leaf 1396755360))) (.node 2327925600 (.node 2017535520 (.node 1780178400 (.leaf 1662804000) .empty) (.leaf 2069267200)) (.node 2560718160 (.leaf 2450448000) (.leaf 2586584000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3325608000 (.node 2909907000 (.node 2826766800 (.node 2793510720 (.leaf 2660486400) .empty) (.leaf 2845242400)) (.node 3174444000 (.leaf 3103900800) (.leaf 3297894600))) (.node 3834230400 (.node 3724680960 (.leaf 3621217600) (.leaf 3824449200)) (.node 3928374450 (.leaf 3879876000) (.leaf 4190266080))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2618916300 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5354228880 (.node 5079110400 (.node 4867480800 (.node 4822131600 (.leaf 4323290400) .empty) (.leaf 4988412000)) (.node 5302497200 (.leaf 5237832600) (.leaf 5320972800))) (.node 5888282400 (.node 5587021440 (.leaf 5528823300) (.leaf 5819814000)) (.node 5986094400 (.leaf 5909349600) (.leaf 6088420800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6625634400 (.node 6446563200 (.node 6267492000 (.leaf 6207801600) .empty) (.leaf 6466460000)) (.node 6789783000 (.leaf 6772147200) (.leaf 6804705600))) (.node 7449361920 (.node 7162848000 (.leaf 7129272150) (.leaf 7242435200)) (.node 7759752000 (.leaf 7501093600) (.leaf 7942334400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6126120000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4267863600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8729721000 (.node 8438730300 (.node 8147739600 (.node 8070142080 (.leaf 8018410400) .empty) (.leaf 8380532160)) (.node 8613324720 (.leaf 8535727200) (.leaf 8676813600))) (.node 9020711700 (.node 8944135200 (.node 8888443200 (.leaf 8846117280) .empty) (.leaf 8979141600)) (.node 9156507360 (.leaf 9037828800) (.leaf 9699690000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11091880800 (.node 10669659000 (.node 10330169850 (.node 10242872640 (.leaf 9976824000) .empty) (.leaf 10581480000)) (.node 10863652800 (.leaf 10793109600) (.leaf 10974506400))) (.node 11639628000 (.node 11329237920 (.leaf 11140786800) (.leaf 11380969600)) (.node 11872420560 (.leaf 11756024280) (.leaf 11898286400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9777287520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12932920000 (.node 12486146400 (.node 12221609400 (.node 12156944800 (.leaf 12138469200) .empty) (.leaf 12415603200)) (.node 12619807200 (.leaf 12609597000) (.leaf 12637310400))) (.node 13191578400 (.node 13136151600 (.leaf 13036383360) (.leaf 13145932800)) (.node 13501968480 (.leaf 13240076850) (.leaf 13579566000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15131516400 (.node 14549535000 (.node 14300114400 (.node 14133834000 (.leaf 14096882800) .empty) (.leaf 14390812800)) (.node 14840525700 (.leaf 14665931280) (.leaf 14898723840))) (.node 15400123200 (.node 15209113920 (.leaf 15199984800) (.leaf 15297796800)) (.node 15519504000 (.leaf 15437822400) (.leaf 15579194400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13634992800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11930618700 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7981459200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16554137600 (.node 16116408000 (.node 16083849600 (.node 15937336800 (.leaf 15778162400) .empty) (.leaf 16101485400)) (.node 16440974550 (.leaf 16295479200) (.leaf 16474550400))) (.node 17293161600 (.node 16812796000 (.node 16761064320 (.leaf 16653621600) .empty) (.leaf 17071454400)) (.node 17381844480 (.leaf 17330112800) (.leaf 17459442000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18349531200 (.node 18041423400 (.node 17925027120 (.node 17847429600 (.leaf 17750432700) .empty) (.leaf 17988516000)) (.node 18200145600 (.leaf 18157819680) (.leaf 18290844000))) (.node 19113494400 (.node 19011392400 (.leaf 18468209760) (.leaf 19088989920)) (.node 19350881550 (.leaf 19288526400) (.leaf 19554575040))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17692234560 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20660339700 (.node 20286208800 (.node 20104812000 (.node 19981361400 (.leaf 19953648000) .empty) (.leaf 20175355200)) (.node 20452489200 (.leaf 20403583200) (.leaf 20640940320))) (.node 21184122960 (.node 20718537840 (.leaf 20692672000) (.leaf 20951330400)) (.node 21242321100 (.leaf 21209988800) (.leaf 21450171600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22551779250 (.node 22009478400 (.node 21931509600 (.node 21921299400 (.leaf 21797848800) .empty) (.leaf 21949012800)) (.node 22447854000 (.leaf 22348085760) (.leaf 22457635200))) (.node 22946695200 (.node 22813670880 (.leaf 22614134400) (.leaf 22891268400)) (.node 23434451040 (.leaf 23408585200) (.leaf 23553129600))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21727305600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19893182400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24609499200 (.node 24152228100 (.node 23977633680 (.node 23861237400 (.leaf 23702515200) .empty) (.leaf 24094029960)) (.node 24443218800 (.leaf 24210426240) (.leaf 24520816320))) (.node 25089864800 (.node 24890896800 (.leaf 24831206400) (.leaf 25069968000)) (.node 25428110400 (.leaf 25249039200) (.leaf 25607181600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26641815200 (.node 26124498400 (.node 25965324000 (.node 25865840000 (.leaf 25786252800) .empty) (.leaf 26072766720)) (.node 26383156800 (.leaf 26144395200) (.leaf 26604864000))) (.node 27062135100 (.node 26771144400 (.leaf 26693546880) (.leaf 27003936960)) (.node 27236729520 (.leaf 27159132000) (.leaf 27300218400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25752676950 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 28425196800 (.node 27779912160 (.node 27602546400 (.node 27511848000 (.leaf 27469522080) .empty) (.leaf 27661233600)) (.node 28323094800 (.leaf 27805778000) (.leaf 28400692320))) (.node 28866277440 (.node 28662583950 (.leaf 28600228800) (.leaf 28766509200)) (.node 29265350400 (.leaf 29204884800) (.leaf 29293063800))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 60817056300 (.node 30004374400 (.node 29764191600 (.node 29715285600 (.leaf 29487057600) .empty) (.leaf 29972042100)) (.node 30263032800 (.leaf 30030240240) (.leaf 60681260640))) (.node 60991650720 (.node 60893632800 (.leaf 60858626400) (.leaf 60949324800)) (.node 61160954400 (.leaf 61108047000) (.leaf 61224443280))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29416514400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27353125800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23611816800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15758265600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 62708495850 (.node 61895433600 (.node 61819357600 (.node 61767625920 (.leaf 61399037700) .empty) (.leaf 61856308800)) (.node 62336674400 (.leaf 62078016000) (.leaf 62388406080))) (.node 63212133600 (.node 63047985000 (.node 63033062400 (.leaf 62853991200) .empty) (.leaf 63065620800)) (.node 63570276000 (.leaf 63391204800) (.leaf 63749347200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 64535270800 (.node 64250746560 (.node 64017954000 (.node 63949485600 (.leaf 63928418400) .empty) (.leaf 64107489600)) (.node 64483539120 (.leaf 64308944700) (.leaf 64516795200))) (.node 64758657600 (.node 64569304800 (.leaf 64561136640) (.leaf 64599935400)) (.node 64987923000 (.leaf 64970287200) (.leaf 65015636400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 63851673600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 66216550400 (.node 65957892000 (.node 65618402850 (.node 65569904400 (.leaf 65514477600) .empty) (.leaf 65647501920)) (.node 66013318800 (.leaf 66003537600) (.leaf 66113087040))) (.node 66874953600 (.node 66663324000 (.leaf 66512160000) (.leaf 66733867200)) (.node 66992525600 (.leaf 66927861000) (.leaf 67011001200))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 67820232480 (.node 67277049840 (.node 67218851700 (.node 67177281600 (.leaf 67099032000) .empty) (.leaf 67251184000)) (.node 67509842400 (.leaf 67387320000) (.leaf 67768500800))) (.node 68441012640 (.node 68174964000 (.leaf 67897830000) (.leaf 68285817600)) (.node 68567990400 (.leaf 68479811400) (.leaf 68819300550))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 67044257280 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 65181916800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 70170328800 (.node 69837768000 (.node 69172646400 (.node 69153084000 (.leaf 68932463600) .empty) (.leaf 69449780400)) (.node 70070560560 (.leaf 69992963040) (.leaf 70128758700))) (.node 70613743200 (.node 70472656800 (.node 70419749400 (.leaf 70303353120) .empty) (.leaf 70536145680)) (.node 71062992000 (.leaf 70710740100) (.leaf 71131060000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 72377323200 (.node 72020198250 (.node 71648376800 (.node 71389718400 (.leaf 71207136000) .empty) (.leaf 71700108480)) (.node 72344764800 (.leaf 72165693600) (.leaf 72359687400))) (.node 72830815200 (.node 72702907200 (.leaf 72523836000) (.leaf 72786473760)) (.node 73061049600 (.leaf 72881978400) (.leaf 73163376000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 71168011200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 73846973200 (.node 73562448960 (.node 73419192000 (.node 73329656400 (.leaf 73261188000) .empty) (.leaf 73446052680)) (.node 73620647100 (.leaf 73598263200) (.leaf 73828497600))) (.node 74070360000 (.node 73881007200 (.leaf 73872839040) (.leaf 73911637800)) (.node 74299625400 (.leaf 74281989600) (.leaf 74327338800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 75424789440 (.node 74959204320 (.node 74881606800 (.node 74826180000 (.leaf 74493619200) .empty) (.leaf 74930105250)) (.node 75269594400 (.leaf 75010936000) (.leaf 75325021200))) (.node 75823862400 (.node 75528252800 (.leaf 75491301600) (.leaf 75786911200)) (.node 76045569600 (.leaf 75975026400) (.leaf 76186656000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 74356682400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 73240120800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 68906597760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 77209532400 (.node 76562886400 (.node 76488984000 (.node 76410734400 (.leaf 76355959680) .empty) (.leaf 76530554100)) (.node 76821544800 (.leaf 76588752240) (.leaf 77131934880))) (.node 77879692800 (.node 77752715040 (.node 77556679200 (.leaf 77486666400) .empty) (.leaf 77791513800)) (.node 78131002950 (.leaf 78091322400) (.leaf 78218300160))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 79731451800 (.node 79382262960 (.node 78761482800 (.node 78484348800 (.leaf 78464786400) .empty) (.leaf 79149470400)) (.node 79482031200 (.leaf 79440461100) (.leaf 79615055520))) (.node 80374694400 (.node 79847848080 (.leaf 79784359200) (.leaf 79925445600)) (.node 80479713600 (.leaf 80442762400) (.leaf 80518838400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 78244166000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 81835538400 (.node 81614332800 (.node 81040909950 (.node 81011810880 (.leaf 80960079200) .empty) (.leaf 81477396000)) (.node 81671389800 (.leaf 81643676400) (.leaf 81689025600))) (.node 82193680800 (.node 82098176160 (.leaf 82014609600) (.leaf 82142517600)) (.node 82372752000 (.leaf 82350368100) (.leaf 82408566240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 83382062400 (.node 82932349500 (.node 82874151360 (.node 82730894400 (.leaf 82641358800) .empty) (.leaf 82909965600)) (.node 83140200000 (.leaf 83089036800) (.leaf 83184541440))) (.node 83668384800 (.node 83611327800 (.leaf 83593692000) (.leaf 83639041200)) (.node 84050366400 (.leaf 83805321600) (.leaf 84137882400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 82551823200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 80701420800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 85357272000 (.node 84803004000 (.node 84581296800 (.node 84322638400 (.leaf 84270906720) .empty) (.leaf 84636723600)) (.node 85098613600 (.leaf 84839955200) (.leaf 85286728800))) (.node 85722436800 (.node 85551265800 (.leaf 85498358400) (.leaf 85667662080)) (.node 85800686400 (.leaf 85784058360) (.leaf 85842256500))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 87403024800 (.node 86798368800 (.node 86443637280 (.node 86133247200 (.leaf 85900454640) .empty) (.leaf 86521234800)) (.node 87064417440 (.leaf 86868381600) (.leaf 87191395200))) (.node 87776488800 (.node 87530002560 (.leaf 87442705350) (.leaf 87555868400)) (.node 88073185200 (.leaf 87796051200) (.leaf 88461172800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 85874588800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 89237148000 (.node 88926757920 (.node 88793733600 (.node 88752163500 (.leaf 88719831200) .empty) (.leaf 88871983200)) (.node 89096061600 (.leaf 89043154200) (.leaf 89159550480))) (.node 89791416000 (.node 89495806400 (.leaf 89307691200) (.leaf 89754464800)) (.node 90271781600 (.leaf 90013123200) (.leaf 90323513280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 91409878560 (.node 90955378800 (.node 90789098400 (.node 90544053600 (.leaf 90456537600) .empty) (.leaf 90926035200)) (.node 91000728000 (.leaf 90983092200) (.leaf 91326312000))) (.node 91684454400 (.node 91505383200 (.leaf 91454220000) (.leaf 91662070500)) (.node 91863525600 (.leaf 91720268640) (.leaf 91953061200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 90352612350 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 88693965360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 84241807650 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 76239563400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 61302040800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 20 30263032800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (20 * (maximumGapScale / 10) : ℕ) 25607181600 =
      [0, 2327925600, 2327925600, 4655851200, 4655851200, 9311702400, 9311702400, 18623404800, 18623404800, 48886437600, 48886437600, 53542288800, 53542288800, 69837768000, 69837768000, 86133247200, 86133247200, 93117024000, 93117024000, 114068354400, 114068354400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 20 25607181600 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 20 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 20 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 20 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 20 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 20 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 20 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 20 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 20 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 20 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 20 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 20 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 20 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 20 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 20 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 20 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 20 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 20 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 20 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 20 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 20 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 20 20 phases = true := by
  decide +kernel

theorem exactSample_53_20 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((20 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 20 (by decide) 30263032800 25607181600 phases ?_ phasesBound witnessGap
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
