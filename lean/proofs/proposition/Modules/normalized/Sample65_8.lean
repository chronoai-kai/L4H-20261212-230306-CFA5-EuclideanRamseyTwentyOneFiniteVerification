import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 219098880 (.node 103463360 (.node 51731680 (.leaf 0) .empty) (.leaf 155195040)) (.node 399072960 (.leaf 290990700) (.leaf 465585120))) (.node 1015822080 (.node 710629920 (.leaf 698377680) (.leaf 872972100)) (.node 1130706720 (.leaf 1060499440) (.leaf 1241560320))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2871108240 (.node 2327925600 (.node 2158621920 (.node 2017535520 (.leaf 1965803840) .empty) (.leaf 2261413440)) (.node 2627230320 (.leaf 2589817230) (.leaf 2793510720))) (.node 3724680960 (.node 3301421760 (.leaf 3259095840) (.leaf 3392120160)) (.node 3943779840 (.leaf 3879876000) (.leaf 4015671660))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1670628960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4855387680 (.node 4597653060 (.node 4423058640 (.node 4306662360 (.leaf 4190266080) .empty) (.leaf 4435310880)) (.node 4740503040 (.leaf 4655851200) (.leaf 4785180400))) (.node 5620277520 (.node 4966241280 (.leaf 4888643760) (.leaf 5395309920)) (.node 5742216480 (.leaf 5690484800) (.leaf 5883302880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7116801120 (.node 6518191680 (.node 6314498190 (.leaf 6052606560) (.leaf 6351911280)) (.node 6983776800 (.leaf 6595789200) (.leaf 7026102720))) (.node 7914947040 (.node 7604556960 (.leaf 7449361920) (.leaf 7848434880)) (.node 8147739600 (.leaf 8031343320) (.leaf 8322334020))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5986094400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4123753920 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9415165760 (.node 8674585920 (.node 8580068640 (.node 8509861360 (.leaf 8465184000) .empty) (.leaf 8613324720)) (.node 9119990880 (.leaf 8690922240) (.leaf 9344958480))) (.node 9710775360 (.node 9518629120 (.leaf 9466897440) (.leaf 9607983840)) (.node 10039179150 (.leaf 9777287520) (.leaf 10242872640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11639628000 (.node 10902451560 (.node 10708457760 (.leaf 10571520960) (.leaf 10841482080)) (.node 11329237920 (.leaf 11174042880) (.leaf 11573115840))) (.node 12105213120 (.node 11872420560 (.leaf 11756024280) (.leaf 12047014980)) (.node 12338005680 (.leaf 12189864960) (.leaf 12399266880))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10320470160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13763860110 (.node 13243310080 (.node 13139846720 (.node 13069639440 (.leaf 12844671840) .empty) (.leaf 13191578400)) (.node 13435456320 (.leaf 13332664800) (.leaf 13501968480))) (.node 14566163040 (.node 14045151120 (.leaf 13967553600) (.leaf 14296201920)) (.node 14771746080 (.leaf 14627132520) (.leaf 14898723840))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15914545920 (.node 15597101520 (.node 15364308960 (.leaf 15297796800) (.leaf 15480705240)) (.node 15771695940 (.leaf 15713497800) (.leaf 15829894080))) (.node 16794320400 (.node 16428503520 (.leaf 16062686640) (.leaf 16638541920)) (.node 16916259360 (.leaf 16864527680) (.leaf 16967991040))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15053918880 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12415603200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8380532160 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18496427040 (.node 17873295440 (.node 17488541070 (.node 17226649440 (.leaf 17160137280) .empty) (.leaf 17692234560)) (.node 18290844000 (.leaf 18020882880) (.leaf 18351813480))) (.node 19088989920 (.node 18778599840 (.leaf 18623404800) (.leaf 19022477760)) (.node 19321782480 (.leaf 19205386200) (.leaf 19472412960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20782026720 (.node 20363222880 (.node 19787367600 (.node 19639226880 (.leaf 19554575040) .empty) (.leaf 20153184480)) (.node 20640940320 (.leaf 20519001360) (.leaf 20692672000))) (.node 21597976400 (.node 21416915520 (.leaf 20951330400) (.leaf 21504212730)) (.node 22015524960 (.leaf 21745563840) (.leaf 22076494440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19496376900 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23279256000 (.node 22930067160 (.node 22747158720 (.node 22503280800 (.leaf 22348085760) .empty) (.leaf 22813670880)) (.node 23197093920 (.leaf 23046463440) (.leaf 23221057860))) (.node 24055231200 (.node 23512048560 (.leaf 23363907840) (.leaf 23877865440)) (.node 24365621280 (.leaf 24243682320) (.leaf 24417352960))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25945788960 (.node 25322657360 (.node 25141596480 (.leaf 25008572160) (.leaf 25228893690)) (.node 25740205920 (.leaf 25607181600) (.leaf 25801175400))) (.node 26471839680 (.node 26279693440 (.leaf 26227961760) (.leaf 26331425120)) (.node 26654748120 (.leaf 26538351840) (.leaf 26771144400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24602497920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22221108000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28142033920 (.node 27602546400 (.node 27088588800 (.node 27003936960 (.leaf 26945738820) .empty) (.leaf 27236729520)) (.node 27968363280 (.leaf 27779912160) (.leaf 28090302240))) (.node 28733253120 (.node 28373304960 (.leaf 28327178880) (.leaf 28527670080)) (.node 28953574650 (.leaf 28866277440) (.leaf 29331862560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30379429080 (.node 30004374400 (.node 29670469920 (.leaf 29525856360) (.leaf 29952642720)) (.node 30196520640 (.leaf 30056106080) (.leaf 30263032800))) (.node 30813269760 (.node 30670419780 (.leaf 30646455840) (.leaf 30728617920)) (.node 30961410480 (.leaf 30845014200) (.leaf 31194203040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29464886880 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32590958400 (.node 32097985920 (.node 31866714880 (.node 31814983200 (.leaf 31504593120) .empty) (.leaf 31970178240)) (.node 32457934080 (.leaf 32252351040) (.leaf 32566453920))) (.node 33250537320 (.node 33056543520 (.leaf 32678255610) (.leaf 33189567840)) (.node 33677323680 (.leaf 33395150880) (.leaf 33729055360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 34977082140 (.node 34453298880 (.node 34142908800 (.leaf 33987713760) (.leaf 34395100740)) (.node 34686091440 (.leaf 34537950720) (.leaf 34918884000))) (.node 35591395840 (.node 35229274080 (.leaf 35051908320) (.leaf 35539664160)) (.node 35822666880 (.leaf 35694859200) (.leaf 35977032000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33780787040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31327227360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26921774880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17057345760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 37274196960 (.node 36781224480 (.node 36315639360 (.node 36291134880 (.leaf 36182615040) .empty) (.leaf 36402936570)) (.node 36975218280 (.leaf 36914248800) (.leaf 37119831840))) (.node 37867589760 (.node 37505468000 (.leaf 37402004640) (.leaf 37557199680)) (.node 38119781700 (.leaf 38044955520) (.leaf 38177979840))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 78387603840 (.node 77918995440 (.node 77675117520 (.node 77287129920 (.leaf 77244804000) .empty) (.leaf 77752715040)) (.node 78247399230 (.leaf 78218300160) (.leaf 78284812320))) (.node 79304665440 (.node 78580421920 (.leaf 78528690240) (.leaf 78683885280)) (.node 79673253660 (.leaf 79415519040) (.leaf 79847848080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 38410772400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 80494494080 (.node 80327126880 (.node 80255235060 (.node 80147152800 (.leaf 80080640640) .empty) (.leaf 80313433200)) (.node 80391030720 (.leaf 80350189920) (.leaf 80442762400))) (.node 81277859520 (.node 80969484960 (.leaf 80546225760) (.leaf 81011810880)) (.node 81477396000 (.leaf 81399798480) (.leaf 81643676400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 83029346400 (.node 82112284800 (.node 81972080190 (.leaf 81942981120) (.leaf 82009493280)) (.node 82305102880 (.leaf 82253371200) (.leaf 82408566240))) (.node 83688925320 (.node 83551366080 (.leaf 83140200000) (.leaf 83572529040)) (.node 83871833760 (.leaf 83805321600) (.leaf 83979916020))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 81778656960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 79964244360 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 84736491840 (.node 84219175040 (.node 84115711680 (.node 84074870880 (.leaf 84051807840) .empty) (.leaf 84167443360)) (.node 84581296800 (.leaf 84270906720) (.leaf 84694165920))) (.node 85368357360 (.node 85124479440 (.leaf 85002540480) (.leaf 85202076960)) (.node 85667662080 (.leaf 85503337920) (.leaf 85696761150))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 87413606280 (.node 86560033560 (.node 86029783840 (.leaf 85978052160) (.leaf 86133247200)) (.node 87276047040 (.leaf 86864880960) (.leaf 87297210000))) (.node 87762795120 (.node 87596514720 (.leaf 87530002560) (.leaf 87704596980)) (.node 87943856000 (.leaf 87840392640) (.leaf 87995587680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 85836965760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 89392343040 (.node 88849160400 (.node 88461172800 (.node 88418846880 (.leaf 88314145920) .empty) (.leaf 88727221440)) (.node 89093038320 (.leaf 88926757920) (.leaf 89228018880))) (.node 89754464800 (.node 89561646720 (.leaf 89421442110) (.leaf 89702733120)) (.node 90284714520 (.leaf 89857928160) (.leaf 90589561920))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 91565073600 (.node 91321195680 (.node 91138287240 (.leaf 91000728000) (.leaf 91254683520)) (.node 91429277940 (.leaf 91371079800) (.leaf 91487476080))) (.node 92038826880 (.node 91720268640 (.leaf 91668536960) (.leaf 92030658720)) (.node 92143527840 (.leaf 92086085520) (.leaf 92185853760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 90679548960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 88305977760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 84038114160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 93582609120 (.node 93117024000 (.node 92817719280 (.node 92651438880 (.leaf 92573841360) .empty) (.leaf 92952699840)) (.node 93479145760 (.leaf 93146123070) (.leaf 93530877440))) (.node 94668974400 (.node 94314242880 (.leaf 94009395480) (.leaf 94404229920)) (.node 94862968200 (.leaf 94725408960) (.leaf 94979364480))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 95868208800 (.node 95393217920 (.node 95212157040 (.leaf 95153958900) (.leaf 95289754560)) (.node 95755339680 (.leaf 95444949600) (.leaf 95810766480))) (.node 96376119840 (.node 96278101920 (.leaf 96176583360) (.leaf 96298522320)) (.node 97161794730 (.leaf 96841704960) (.leaf 97203826720))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 95045876640 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 98878639860 (.node 98393655360 (.node 98038923840 (.node 97734076440 (.leaf 97307290080) .empty) (.leaf 98128910880)) (.node 98587649160 (.leaf 98450089920) (.leaf 98704045440))) (.node 99480020640 (.node 99117898880 (.leaf 98936838000) (.leaf 99169630560)) (.node 99580440960 (.leaf 99535447440) (.leaf 99592889760))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 101031971040 (.node 100566385920 (.node 100023203280 (.leaf 100002782880) (.leaf 100100800800)) (.node 100928507680 (.leaf 100886475690) (.leaf 100980239360))) (.node 101937275440 (.node 101763604800 (.leaf 101458757400) (.leaf 101853591840)) (.node 102174770880 (.leaf 102118336320) (.leaf 102312330120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 99901264320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 97255558400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 103625945280 (.node 103204701600 (.node 102842579840 (.node 102661518960 (.leaf 102603320820) .empty) (.leaf 102894311520)) (.node 103305121920 (.leaf 103260128400) (.leaf 103317570720))) (.node 104291066880 (.node 103825481760 (.leaf 103747884240) (.leaf 104242057920)) (.node 104756652000 (.leaf 104611156650) (.leaf 105183438360))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 106567260800 (.node 106037011080 (.node 105843017280 (.leaf 105661956400) (.leaf 105899451840)) (.node 106386199920 (.leaf 106328001780) (.leaf 106502596200))) (.node 107472565200 (.node 106984809360 (.leaf 106618992480) (.leaf 107029802880)) (.node 108015747840 (.leaf 107966738880) (.leaf 108335837610))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 105488285760 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 110343673440 (.node 109624132800 (.node 109386637360 (.node 109212966720 (.leaf 108908119320) .empty) (.leaf 109567698240)) (.node 110110880880 (.leaf 110052682740) (.leaf 110291941760))) (.node 110709490320 (.node 110576466000 (.leaf 110395405120) (.leaf 110634664140)) (.node 111063214080 (.leaf 110754483840) (.leaf 111197246160))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 113214781680 (.node 112206013920 (.node 111779227560 (.leaf 111740428800) (.leaf 112060518570)) (.node 112671599040 (.leaf 112632800280) (.leaf 112937647680))) (.node 113777363700 (.node 113348813760 (.leaf 113292379200) (.leaf 113702537520)) (.node 114016622720 (.leaf 113835561840) (.leaf 114068354400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 111474380160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 108481332960 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 102428726400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 92451902400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 36121645560 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 8 33588640800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 27602546400 =
      [0, 5121436320, 5853070080, 11107530720, 13768017120, 18157819680, 51746460480, 51746460480, 54672995520, 64849356000, 69970792320, 74826180000, 76289447520, 83007175680, 88660709280, 110277161280, 113935330080, 118059084000, 121850277120, 140806242720, 143001144000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 8 27602546400 = 33588640800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 8 20 phases = true := by
  decide +kernel

theorem exactSample_65_8 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((33588640800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 8 (by decide) 33588640800 27602546400 phases ?_ phasesBound witnessGap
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
