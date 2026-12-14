import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1862340480 (.node 931170240 (.node 465585120 (.node 447678000 (.leaf 432329040) .empty) (.leaf 643602960)) (.node 1163962800 (.leaf 964426320) (.leaf 1496523600))) (.node 2137458960 (.node 2028620880 (.leaf 1925829360) (.leaf 2095133040)) (.node 2677114440 (.leaf 2327925600) (.leaf 2793510720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3525144480 (.node 3181498320 (.node 3026303280 (.leaf 2871108240) (.leaf 3103900800)) (.node 3336693360 (.leaf 3259095840) (.leaf 3491888400))) (.node 4190266080 (.node 3791193120 (.leaf 3738374640) (.leaf 4057241760)) (.node 4566315600 (.leaf 4423058640) (.leaf 4592362320))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2805762960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5569114320 (.node 5035670640 (.node 4803991920 (.leaf 4772247480) (.leaf 4888643760)) (.node 5354228880 (.leaf 5067714960) (.leaf 5553765360))) (.node 6052606560 (.node 5742216480 (.leaf 5587021440) (.leaf 5765039280)) (.node 6085862640 (.leaf 6070513680) (.leaf 6285399120))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8147739600 (.node 7216569360 (.node 6983776800 (.leaf 6833146320) (.leaf 7047265680)) (.node 7914947040 (.leaf 7258895280) (.leaf 7992544560))) (.node 8458129680 (.node 8302934640 (.leaf 8225337120) (.leaf 8380532160)) (.node 8646580800 (.leaf 8613324720) (.leaf 8859810960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6617959920 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4655851200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10010080080 (.node 9713798640 (.node 9544494960 (.leaf 9311702400) (.leaf 9687751920)) (.node 9893683800 (.leaf 9777287520) (.leaf 9925428240))) (.node 10675201680 (.node 10189151280 (.leaf 10157106960) (.leaf 10475665200)) (.node 10708457760 (.leaf 10690550640) (.leaf 10863652800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12168702000 (.node 11639628000 (.node 11207298960 (.leaf 11191950000) (.leaf 11406835440)) (.node 11954582640 (.leaf 11739396240) (.leaf 12105213120))) (.node 12570798240 (.node 12380331600 (.leaf 12338005680) (.leaf 12387014640)) (.node 13269175920 (.leaf 13235919840) (.leaf 13424370960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11174042880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14665931280 (.node 13981247280 (.node 13734761040 (.leaf 13579566000) (.leaf 13768017120)) (.node 14433138720 (.leaf 14034065760) (.leaf 14623605360))) (.node 15049354320 (.node 14898723840 (.leaf 14835234960) (.leaf 15015120120)) (.node 15264540720 (.leaf 15131516400) (.leaf 15310587600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16528271760 (.node 15985089120 (.node 15811986960 (.leaf 15796638000) (.leaf 15829894080)) (.node 16313386320 (.leaf 16295479200) (.leaf 16328735280))) (.node 17110253160 (.node 16860832560 (.leaf 16814785680) (.leaf 17076018960)) (.node 17290138320 (.leaf 17226649440) (.leaf 17459442000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15597101520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13501968480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8912629440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 37564254000 (.node 18545807280 (.node 18357356160 (.node 17692234560 (.leaf 17508450960) .empty) (.leaf 18390612240)) (.node 37300530960 (.leaf 18623404800) (.leaf 37479602160))) (.node 37801930320 (.node 37712394720 (.leaf 37595998440) (.leaf 37775883600)) (.node 38177979840 (.leaf 37945187280) (.leaf 38303329680))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 39186747600 (.node 38843101440 (.node 38577052800 (.leaf 38410772400) (.leaf 38629871280)) (.node 39031552560 (.leaf 38876357520) (.leaf 39109150080))) (.node 39562482960 (.node 39341942640 (.leaf 39264345120) (.leaf 39497137680)) (.node 39691131480 (.leaf 39574735200) (.leaf 39697978320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 38311004160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 41204283120 (.node 40273112880 (.node 40040320320 (.leaf 40019157360) (.leaf 40230786960)) (.node 40505905440 (.leaf 40339625040) (.leaf 40871722320))) (.node 41792390640 (.node 41437075680 (.leaf 41403819600) (.leaf 41724642960)) (.node 41920567920 (.leaf 41902660800) (.leaf 41935916880))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 43166391840 (.node 42833831040 (.node 42601038480 (.leaf 42421967280) (.leaf 42685690320)) (.node 42923366640 (.leaf 42897319920) (.leaf 43066623600))) (.node 43532208720 (.node 43424766000 (.leaf 43299416160) (.leaf 43432440480)) (.node 43964537760 (.leaf 43698489120) (.leaf 44230586400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 42368245920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 39807527760 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 44928964080 (.node 44696171520 (.node 44540976480 (.leaf 44463378960) (.leaf 44618574000)) (.node 44812567800 (.leaf 44773769040) (.leaf 44819414640))) (.node 45394549200 (.node 45161756640 (.leaf 45140593680) (.leaf 45352223280)) (.node 45627341760 (.leaf 45461061360) (.leaf 45993158640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 47722474800 (.node 46913826960 (.node 46558512000 (.leaf 46525255920) (.leaf 46846079280)) (.node 47489682240 (.leaf 47024097120) (.leaf 47543403600))) (.node 48018756240 (.node 47914186320 (.leaf 47807126640) (.leaf 47955267360)) (.node 48287828160 (.leaf 48044802960) (.leaf 48420852480))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 46325719440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 49429620240 (.node 48886437600 (.node 48653645040 (.leaf 48553876800) (.leaf 48819925440)) (.node 49143734640 (.leaf 49047601680) (.leaf 49352022720))) (.node 49817607840 (.node 49662412800 (.leaf 49584815280) (.leaf 49740010320)) (.node 49934004120 (.leaf 49895205360) (.leaf 49940850960))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 51447155760 (.node 50515985520 (.node 50283192960 (.leaf 50262030000) (.leaf 50473659600)) (.node 50748778080 (.leaf 50582497680) (.leaf 51114594960))) (.node 52145533440 (.node 51679948320 (.leaf 51646692240) (.leaf 52029137160)) (.node 52611118560 (.leaf 52300728480) (.leaf 52664839920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 50050400400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 48546202320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 44308183920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17501767920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 53667638640 (.node 53143215840 (.node 53035622640 (.node 52928562960 (.leaf 52843911120) .empty) (.leaf 53076703680)) (.node 53409264480 (.leaf 53166239280) (.leaf 53542288800))) (.node 54007873920 (.node 53775081360 (.leaf 53675313120) (.leaf 53941361760)) (.node 54265170960 (.leaf 54169038000) (.leaf 54473459040))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 55171836720 (.node 54939044160 (.node 54783849120 (.leaf 54706251600) (.leaf 54861446640)) (.node 55055440440 (.leaf 55016641680) (.leaf 55062287280))) (.node 55637421840 (.node 55404629280 (.leaf 55383466320) (.leaf 55595095920)) (.node 56130394320 (.leaf 55703934000) (.leaf 56236031280))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 54551056560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 57422164800 (.node 56801384640 (.node 56568592080 (.leaf 56495078640) (.leaf 56768128560)) (.node 57150573480 (.leaf 57034177200) (.leaf 57266969760))) (.node 58049999280 (.node 57838369680 (.leaf 57732554880) (.leaf 57965347440)) (.node 58198140000 (.leaf 58157058960) (.leaf 58264652160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 59594895360 (.node 58796749440 (.node 58663725120 (.leaf 58530700800) (.leaf 58789074960)) (.node 59129310240 (.leaf 58896517680) (.leaf 59290474320))) (.node 60060480480 (.node 59827687920 (.leaf 59791873680) (.leaf 59982882960)) (.node 60293273040 (.leaf 60138078000) (.leaf 60504902640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 58287675600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 56335799520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 61690028400 (.node 61251830640 (.node 60758858160 (.leaf 60716532240) (.leaf 60825370320)) (.node 61457235840 (.leaf 61357467600) (.leaf 61616514960))) (.node 62272009800 (.node 61922820960 (.leaf 61889564880) (.leaf 62155613520)) (.node 62543601120 (.leaf 62388406080) (.leaf 62853991200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 63785161440 (.node 63278495280 (.node 63120039840 (.leaf 63086783760) (.leaf 63171435600)) (.node 63409111920 (.leaf 63386088480) (.leaf 63652137120))) (.node 64017954000 (.node 63910511280 (.leaf 63846422640) (.leaf 63918185760)) (.node 64346602320 (.leaf 64250746560) (.leaf 64411910640))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 62959806000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 65647501920 (.node 65181916800 (.node 64949124240 (.leaf 64913310000) (.leaf 65104319280)) (.node 65414709360 (.leaf 65259514320) (.leaf 65626338960))) (.node 66373266960 (.node 65946806640 (.leaf 65880294480) (.leaf 66345879600)) (.node 66578672160 (.leaf 66478903920) (.leaf 66811464720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 68241476160 (.node 67820232480 (.node 67393446120 (.leaf 67277049840) (.leaf 67509842400)) (.node 68081242320 (.leaf 67975427520) (.leaf 68208220080))) (.node 68906597760 (.node 68507524800 (.leaf 68292871920) (.leaf 68773573440)) (.node 69031947600 (.leaf 68967858960) (.leaf 69372182880))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67044257280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 64716331680 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 60526065600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 70747775280 (.node 70225755600 (.node 70034746320 (.node 69533346960 (.leaf 69488579160) .empty) (.leaf 70070560560)) (.node 70380950640 (.leaf 70303353120) (.leaf 70536145680))) (.node 71197766640 (.node 71001730800 (.leaf 70768938240) (.leaf 71068242960)) (.node 71494703280 (.leaf 71467315920) (.leaf 71600340240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 73202678640 (.node 72562810320 (.node 72398486160 (.leaf 72165693600) (.leaf 72514882440)) (.node 72941668800 (.leaf 72631278720) (.leaf 73096863840))) (.node 73628961120 (.node 73362912480 (.leaf 73329656400) (.leaf 73414308240)) (.node 74028034080 (.leaf 73895009760) (.leaf 74153383920))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 71700108480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 75424789440 (.node 75125484720 (.node 74610015480 (.leaf 74589474960) (.leaf 74654783280)) (.node 75191996880 (.leaf 75156182640) (.leaf 75347191920))) (.node 75812777040 (.node 75579984480 (.leaf 75502386960) (.leaf 75657582000)) (.node 75890374560 (.leaf 75869211600) (.leaf 76123167120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 77985507600 (.node 76821544800 (.node 76588752240 (.leaf 76319202960) (.leaf 76721776560)) (.node 77684246640 (.leaf 77519922480) (.leaf 77752715040))) (.node 78324114960 (.node 78112485360 (.leaf 78063105120) (.leaf 78218300160)) (.node 78484348800 (.leaf 78451092720) (.leaf 78549110640))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 76189679280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74493619200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 80313433200 (.node 79731451800 (.node 79615055520 (.leaf 79149470400) (.leaf 79710911280)) (.node 80246921040 (.leaf 79776219600) (.leaf 80277618960))) (.node 80701420800 (.node 80546225760 (.leaf 80468628240) (.leaf 80623823280)) (.node 80934213360 (.leaf 80779018320) (.leaf 80990647920))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 82408566240 (.node 81477396000 (.node 81280417680 (.leaf 81244603440) (.leaf 81311115600)) (.node 81843212880 (.leaf 81710188560) (.leaf 81942981120))) (.node 83106943920 (.node 82805682960 (.leaf 82641358800) (.leaf 83073687840)) (.node 83339736480 (.leaf 83233921680) (.leaf 83445551280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 81011810880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 84969284400 (.node 84270906720 (.node 83670546960 (.leaf 83605785120) (.leaf 83871833760)) (.node 84852888120 (.leaf 84736491840) (.leaf 84897655920))) (.node 85590064560 (.node 85399055280 (.leaf 85368357360) (.leaf 85434869520)) (.node 85745259600 (.leaf 85667662080) (.leaf 85822857120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 86948021160 (.node 86366039760 (.node 86112084240 (.leaf 86055649680) (.leaf 86133247200)) (.node 86432551920 (.leaf 86401854000) (.leaf 86831624880))) (.node 88195124160 (.node 87530002560 (.leaf 87064417440) (.leaf 87927119280)) (.node 88355358000 (.leaf 88228380240) (.leaf 88461172800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 85900454640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 83572529040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 78750397440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 69468038640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 52716933360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 60 11 32125373280) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 80779018320 =
      [0, 7449361920, 7449361920, 13967553600, 13967553600, 27935107200, 27935107200, 43299416160, 43299416160, 53542288800, 53542288800, 54939044160, 54939044160, 56335799520, 58663725120, 58663725120, 90789098400, 90789098400, 107550162720, 121517716320, 121517716320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 11 80779018320 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 60 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 60 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 60 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 60 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 60 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 60 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 60 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 60 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 60 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 60 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 60 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 60 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 60 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 60 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 60 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 60 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 60 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 60 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 60 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 60 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 60 11 20 phases = true := by
  decide +kernel

theorem exactSample_60_11 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 60 11 (by decide) 32125373280 80779018320 phases ?_ phasesBound witnessGap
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
