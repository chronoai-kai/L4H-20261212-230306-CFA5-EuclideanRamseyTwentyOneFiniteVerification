import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1396755360 (.node 1008767760 (.node 698377680 (.node 465585120 (.leaf 95855760) .empty) (.leaf 964426320)) (.node 1188467280 (.leaf 1163962800) (.leaf 1197218880))) (.node 1928852640 (.node 1629547920 (.leaf 1551950400) (.leaf 1841177520)) (.node 2327925600 (.leaf 2095133040) (.leaf 2427693840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3491888400 (.node 2893278960 (.node 2660486400 (.leaf 2588105520) (.leaf 2793510720)) (.node 3259095840 (.leaf 3181498320) (.leaf 3392120160))) (.node 4190266080 (.node 3830495760 (.leaf 3724680960) (.leaf 4123753920)) (.node 4423058640 (.leaf 4356546480) (.leaf 4500656160))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2444321880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5640742800 (.node 5080355280 (.node 4733448720 (.leaf 4655851200) (.leaf 4855387680)) (.node 5587021440 (.leaf 5182697520) (.leaf 5604928560))) (.node 5783999760 (.node 5712371280 (.leaf 5676557040) (.leaf 5748185520)) (.node 5855628240 (.leaf 5819814000) (.leaf 6052606560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 6906179280 (.node 6518191680 (.leaf 6401795400) (.leaf 6581680560)) (.node 7216569360 (.leaf 6983776800) (.leaf 7283081520))) (.node 7914947040 (.node 7682154480 (.leaf 7572605040) (.leaf 7809132240)) (.node 8147739600 (.leaf 7992544560) (.leaf 8312063760))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6362996640 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4592362320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9544494960 (.node 8746349040 (.node 8570998800 (.leaf 8539811280) (.leaf 8613324720)) (.node 9078909840 (.leaf 8846117280) (.leaf 9311702400))) (.node 10242872640 (.node 10010080080 (.leaf 9798450480) (.leaf 10209616560)) (.node 10442409120 (.leaf 10359268920) (.leaf 10560317040))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12105213120 (.node 11639628000 (.node 11174042880 (.leaf 10804313520) (.leaf 11406835440)) (.node 11717225520 (.leaf 11672884080) (.leaf 11905676640))) (.node 12549635280 (.node 12338005680 (.leaf 12260408160) (.leaf 12534041520)) (.node 12803590800 (.leaf 12637310400) (.leaf 13036383360))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10630860240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14122748640 (.node 13601736720 (.node 13368944160 (.leaf 13296563280) (.leaf 13501968480)) (.node 13967553600 (.leaf 13889956080) (.leaf 14100577920))) (.node 14832211680 (.node 14433138720 (.leaf 14200346160) (.leaf 14538953520)) (.node 15065004240 (.leaf 14898723840) (.leaf 15131516400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16456643280 (.node 16295479200 (.node 15788813040 (.leaf 15441906480) (.leaf 15891155280)) (.node 16385014800 (.leaf 16349200560) (.leaf 16420829040))) (.node 16599900240 (.node 16528271760 (.leaf 16492457520) (.leaf 16564086000)) (.node 17071454400 (.leaf 16761064320) (.leaf 17110253160))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15364308960 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13152779640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8380532160 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18623404800 (.node 17991539280 (.node 17692234560 (.node 17614637040 (.leaf 17290138320) .empty) (.leaf 17925027120)) (.node 18390612240 (.leaf 18157819680) (.leaf 18517590000))) (.node 19088989920 (.node 18856197360 (.leaf 18701002320) (.leaf 19020521520)) (.node 19321782480 (.leaf 19279456560) (.leaf 19454806800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20718537840 (.node 20020160160 (.node 19885385520 (.leaf 19787367600) (.leaf 19903763880)) (.node 20419233120 (.leaf 20252952720) (.leaf 20506908240))) (.node 21268774800 (.node 20951330400 (.leaf 20918074320) (.leaf 21150866880)) (.node 21512771280 (.leaf 21339318000) (.leaf 21882500640))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19554575040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23242499280 (.node 22614134400 (.node 22425683280 (.leaf 22381341840) (.leaf 22496226480)) (.node 22846926960 (.leaf 22813670880) (.leaf 23046463440))) (.node 23744841120 (.node 23345768160 (.leaf 23258093040) (.leaf 23512048560)) (.node 24005021040 (.leaf 23861237400) (.leaf 24077401920))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25247411280 (.node 24809035680 (.node 24676011360 (.leaf 24443218800) (.leaf 24744479760)) (.node 24908803920 (.leaf 24831206400) (.leaf 25141596480))) (.node 26072766720 (.node 25773462000 (.leaf 25607181600) (.leaf 25839974160)) (.node 27003936960 (.leaf 26150364240) (.leaf 27093472560))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24310194480 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22115293200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27779912160 (.node 27272543760 (.node 27200915280 (.leaf 27165101040) (.leaf 27236729520)) (.node 27344172240 (.leaf 27308358000) (.leaf 27469522080))) (.node 28633484880 (.node 28323094800 (.leaf 27818710920) (.leaf 28400692320)) (.node 28866277440 (.leaf 28699997040) (.leaf 29099070000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30030240240 (.node 29642252640 (.node 29409460080 (.leaf 29331862560) (.leaf 29564655120)) (.node 29797447680 (.leaf 29728979280) (.leaf 29987914320))) (.node 30495825360 (.node 30263032800 (.leaf 30163264560) (.leaf 30396057120)) (.node 30612221640 (.leaf 30593843280) (.leaf 30728617920))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29226047760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32047775760 (.node 31626532080 (.node 31215366000 (.leaf 31127690880) (.leaf 31426995600)) (.node 31859324640 (.leaf 31659788160) (.leaf 31977232560))) (.node 65330057520 (.node 32590958400 (.leaf 32221229040) (.leaf 65259514320)) (.node 65647501920 (.leaf 65531105640) (.leaf 65680758000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 67319375760 (.node 66811464720 (.node 66345879600 (.leaf 65880294480) (.leaf 66578672160)) (.node 67144025520 (.leaf 67044257280) (.leaf 67277049840))) (.node 67975427520 (.node 67509842400 (.leaf 67350563280) (.leaf 67897830000)) (.node 68208220080 (.leaf 68081242320) (.leaf 68317769520))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 65825519760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30961410480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27129286800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17226649440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 70142189040 (.node 69372182880 (.node 68984195280 (.node 68673805200 (.leaf 68607293040) .empty) (.leaf 69308694000)) (.node 70070560560 (.leaf 69488579160) (.leaf 70106374800))) (.node 70285446000 (.node 70213817520 (.leaf 70178003280) (.leaf 70249631760)) (.node 70321260240 (.leaf 70303353120) (.leaf 70536145680))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 71533828080 (.node 71298012240 (.node 71034986880 (.leaf 71001730800) (.leaf 71234523360)) (.node 71389718400 (.leaf 71344793520) (.leaf 71467315920))) (.node 72282089880 (.node 72059878800 (.leaf 71766620640) (.leaf 72165693600)) (.node 72498254400 (.leaf 72398486160) (.leaf 72631278720))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 70810019280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 73961521920 (.node 73302269040 (.node 73229888160 (.leaf 73096863840) (.leaf 73287330480)) (.node 73562448960 (.leaf 73462680720) (.leaf 73795241520))) (.node 74260826640 (.node 74041727760 (.leaf 74028034080) (.leaf 74049197040)) (.node 74493619200 (.leaf 74338424160) (.leaf 74693155680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 76038515280 (.node 75191996880 (.node 74881606800 (.leaf 74726411760) (.leaf 74925948240)) (.node 75890374560 (.leaf 75424789440) (.leaf 75967972080))) (.node 76389215760 (.node 76239563400 (.leaf 76200764640) (.leaf 76355959680)) (.node 76588752240 (.leaf 76533977520) (.leaf 76821544800))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 74701907280 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 72708876240 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 78606287760 (.node 77852483280 (.node 77519922480 (.leaf 77287129920) (.leaf 77752715040)) (.node 78027833520 (.leaf 77985507600) (.leaf 78218300160))) (.node 79026227280 (.node 78696137520 (.leaf 78683885280) (.leaf 78916677840)) (.node 79315750800 (.leaf 79149470400) (.leaf 79382262960))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 80850646800 (.node 80280177120 (.node 80080640640 (.leaf 80017151760) (.leaf 80197036920)) (.node 80779018320 (.leaf 80313433200) (.leaf 80814832560))) (.node 80993903760 (.node 80922275280 (.leaf 80886461040) (.leaf 80958089520)) (.node 81029718000 (.leaf 81011810880) (.leaf 81065532240))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 79692653040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 82098176160 (.node 81743444640 (.node 81518477040 (.leaf 81477396000) (.leaf 81710188560)) (.node 82006470000 (.leaf 81942981120) (.leaf 82053251280))) (.node 82330968720 (.node 82242285840 (.leaf 82175773680) (.leaf 82257935760)) (.node 82707870960 (.leaf 82475078400) (.leaf 82768336560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 83960516640 (.node 83339736480 (.node 83106943920 (.leaf 82990547640) (.leaf 83206712160)) (.node 83805321600 (.leaf 83417334000) (.leaf 83938345920))) (.node 84503699280 (.node 84171138480 (.leaf 83995788240) (.leaf 84270906720)) (.node 84736491840 (.leaf 84669979680) (.leaf 84750185520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 82874151360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 81244603440 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 77054337360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 86133247200 (.node 85634406000 (.node 85434869520 (.node 85202076960 (.leaf 84969284400) .empty) (.leaf 85590064560)) (.node 85985106480 (.leaf 85900454640) (.leaf 86047481520))) (.node 86948021160 (.node 86746973040 (.leaf 86598832320) (.leaf 86909222400)) (.node 87097673520 (.leaf 87064417440) (.leaf 87242435280))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 88926757920 (.node 88228380240 (.node 87762795120 (.leaf 87530002560) (.leaf 87995587680)) (.node 88560941040 (.leaf 88461172800) (.leaf 88736291280))) (.node 89625135600 (.node 89392343040 (.leaf 89314745520) (.leaf 89404595280)) (.node 89741531880 (.leaf 89734685040) (.leaf 89857928160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 87297210000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 91021890960 (.node 90556305840 (.node 90401110800 (.leaf 90257001120) (.leaf 90474143760)) (.node 90789098400 (.leaf 90725609520) (.leaf 90988634880))) (.node 91630733040 (.node 91559104560 (.leaf 91487476080) (.leaf 91594918800)) (.node 91702361520 (.leaf 91666547280) (.leaf 91720268640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 92884231440 (.node 92418646320 (.node 91809804240 (.leaf 91773990000) (.leaf 91953061200)) (.node 92651438880 (.leaf 92451902400) (.leaf 92714927760))) (.node 93398825520 (.node 93039426480 (.leaf 92966393520) (.leaf 93183536160)) (.node 93476794320 (.leaf 93416328720) (.leaf 93582609120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 91738175760 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 90024208560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 94879596240 (.node 94513779360 (.node 93915169920 (.leaf 93815401680) (.leaf 94125791760)) (.node 94668974400 (.leaf 94646803680) (.leaf 94704246000))) (.node 95458643280 (.node 95212157040 (.leaf 94979364480) (.leaf 95444949600)) (.node 95677742160 (.leaf 95466112560) (.leaf 95910534720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 97455430800 (.node 96693564240 (.node 96342863760 (.leaf 96298522320) (.leaf 96608912400)) (.node 96841704960 (.leaf 96755939280) (.leaf 97307290080))) (.node 97850472720 (.node 97656478920 (.leaf 97617680160) (.leaf 97806131280)) (.node 98005667760 (.leaf 97950893040) (.leaf 98238460320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 96143327280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 99480020640 (.node 98936838000 (.node 98690351760 (.leaf 98682882480) (.leaf 98704045440)) (.node 99269398800 (.leaf 99169630560) (.leaf 99444749040))) (.node 100233825120 (.node 100023203280 (.leaf 99635215680) (.leaf 100100800800)) (.node 100449989640 (.leaf 100333593360) (.leaf 100566385920))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 101697092640 (.node 101182601520 (.node 100965458880 (.leaf 100750169520) (.leaf 101109568560)) (.node 101434067280 (.leaf 101264763600) (.leaf 101497556160))) (.node 102339190800 (.node 102195933840 (.leaf 101730348720) (.leaf 102303376560)) (.node 102410819280 (.leaf 102375005040) (.leaf 102428726400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 100732666320 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 98471252880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 93699005400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 84757654800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 68441012640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 60 23 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (23 * (maximumGapScale / 10) : ℕ) 16528271760 =
      [0, 8380532160, 8380532160, 40971490560, 40971490560, 41902660800, 41902660800, 62853991200, 62853991200, 83805321600, 83805321600, 85202076960, 115930694880, 115930694880, 117793035360, 127104737760, 127104737760, 127570322880, 127570322880, 137347610400, 137347610400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 23 16528271760 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 60 23 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 60 23 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 60 23 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 60 23 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 60 23 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 60 23 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 60 23 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 60 23 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 60 23 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 60 23 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 60 23 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 60 23 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 60 23 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 60 23 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 60 23 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 60 23 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 60 23 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 60 23 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 60 23 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 60 23 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 60 23 20 phases = true := by
  decide +kernel

theorem exactSample_60_23 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 60 23 (by decide) 32590958400 16528271760 phases ?_ phasesBound witnessGap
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
