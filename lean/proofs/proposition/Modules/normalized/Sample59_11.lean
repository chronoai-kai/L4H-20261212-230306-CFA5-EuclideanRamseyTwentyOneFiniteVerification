import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1696060080 (.node 831402000 (.node 290990700 (.node 232792560 (.leaf 77597520) .empty) (.leaf 656051760)) (.node 1163962800 (.leaf 892371480) (.leaf 1290940560))) (.node 2043401360 (.node 1948106160 (.node 1939938000 (.leaf 1862340480) .empty) (.leaf 1949637690)) (.node 2146864720 (.leaf 2095133040) (.leaf 2198596400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3608284680 (.node 2959791120 (.node 2527462080 (.node 2405523120 (.leaf 2353791440) .empty) (.leaf 2779817040)) (.node 3392120160 (.leaf 3026303280) (.leaf 3534214320))) (.node 3899275380 (.node 3753780030 (.leaf 3724680960) (.leaf 3850030800)) (.node 4169103120 (.leaf 4055491440) (.leaf 4172358960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2250328080 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5199033840 (.node 4811046240 (.node 4500656160 (.node 4494687120 (.leaf 4423058640) .empty) (.leaf 4707582880)) (.node 4943418480 (.leaf 4817015280) (.leaf 5088180240))) (.node 5737651920 (.node 5412427020 (.leaf 5354228880) (.leaf 5587021440)) (.node 5952838320 (.leaf 5777488080) (.leaf 6013807800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7526959440 (.node 7268301040 (.node 7164837680 (.node 7061374320 (.leaf 6412376880) .empty) (.leaf 7216569360)) (.node 7371764400 (.leaf 7320032720) (.leaf 7475227760))) (.node 8147739600 (.node 7901253360 (.leaf 7648898400) (.leaf 8081227440)) (.node 8655650640 (.leaf 8419330920) (.leaf 8729721000))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6285399120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4223522160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9544494960 (.node 9234104880 (.node 9020711700 (.node 8971467120 (.leaf 8875216350) .empty) (.leaf 9176927760)) (.node 9293795280 (.leaf 9290539440) (.leaf 9344958480))) (.node 9938451600 (.node 9829019200 (.node 9622092480 (.leaf 9616123440) .empty) (.leaf 9932482560)) (.node 10320470160 (.leaf 10209616560) (.leaf 10475665200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11406835440 (.node 10898924400 (.node 10824854040 (.node 10708457760 (.leaf 10592061480) .empty) (.leaf 10859088240)) (.node 11135244120 (.leaf 11074274640) (.leaf 11284313040))) (.node 12286274000 (.node 11905676640 (.leaf 11533813200) (.leaf 12182810640)) (.node 12389737360 (.leaf 12338005680) (.leaf 12493200720))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10533863340 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13851157320 (.node 13540767240 (.node 13202663760 (.node 13142198160 (.leaf 13022689680) .empty) (.leaf 13269175920)) (.node 13777086960 (.leaf 13601736720) (.leaf 13816923120))) (.node 14355541200 (.node 13996652670 (.leaf 13967553600) (.leaf 14142148020)) (.node 14466394800 (.leaf 14415231600) (.leaf 14665931280))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15655299660 (.node 15331052880 (.node 15053918880 (.node 14950455520 (.leaf 14743528800) .empty) (.leaf 15059887920)) (.node 15441906480 (.leaf 15382216080) (.leaf 15597101520))) (.node 15980524560 (.node 15829894080 (.leaf 15800795010) (.leaf 15946290360)) (.node 16195710960 (.leaf 16020360720) (.leaf 16256680440))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14737559760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12770334720 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8846117280 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 35229274080 (.node 17407710320 (.node 17027112960 (.node 16655249520 (.leaf 16528271760) .empty) (.leaf 17304246960)) (.node 34952140080 (.leaf 17459442000) (.leaf 35096901840))) (.node 35871217200 (.node 35816798160 (.node 35617261680 (.leaf 35545633200) .empty) (.leaf 35867961360)) (.node 36286540290 (.leaf 36190289520) (.leaf 36315639360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 37512858240 (.node 37014017040 (.node 36648200160 (.node 36512617680 (.leaf 36506106000) .empty) (.leaf 36703626960)) (.node 37260503280 (.leaf 37080529200) (.leaf 37479602160))) (.node 37841723920 (.node 37686528880 (.leaf 37634797200) (.leaf 37789992240)) (.node 37945187280 (.leaf 37893455600) (.leaf 37996918960))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 36432035640 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 38749379760 (.node 38114490960 (.node 38092214160 (.node 38090682630 (.leaf 38061583560) .empty) (.leaf 38100382320)) (.node 38236177980 (.leaf 38177979840) (.leaf 38344260240))) (.node 39749329620 (.node 39147948840 (.leaf 38876357520) (.leaf 39208918320)) (.node 40040320320 (.leaf 39807527760) (.leaf 40073576400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 41337307440 (.node 40938234480 (.node 40667069520 (.node 40350710400 (.leaf 40218338160) .empty) (.leaf 40738698000)) (.node 40992653520 (.leaf 40989397680) (.leaf 41311725840))) (.node 41634054000 (.node 41553471960 (.leaf 41437075680) (.leaf 41627542320)) (.node 41825063280 (.leaf 41769636480) (.leaf 42135453360))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 40199599440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 38054736720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 43066623600 (.node 42807965200 (.node 42704501840 (.node 42634294560 (.leaf 42601038480) .empty) (.leaf 42756233520)) (.node 42911428560 (.leaf 42859696880) (.leaf 43014891920))) (.node 43299416160 (.node 43212118950 (.leaf 43176173040) (.leaf 43235927280)) (.node 43465696560 (.leaf 43357614300) (.leaf 43870816080))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 45472146720 (.node 45161756640 (.node 44870765940 (.node 44330354640 (.leaf 44269385160) .empty) (.leaf 44928964080)) (.node 45321035760 (.leaf 45195012720) (.leaf 45339774480))) (.node 46134007920 (.node 46110834000 (.leaf 45860134320) (.leaf 46114089840)) (.node 46458743760 (.leaf 46433162160) (.leaf 46558512000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 43997793840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 47722474800 (.node 46946499600 (.node 46791304560 (.node 46755490320 (.leaf 46748978640) .empty) (.leaf 46891072800)) (.node 47323401840 (.leaf 47077818480) (.leaf 47428421040))) (.node 47981133200 (.node 47877669840 (.leaf 47825938160) (.leaf 47929401520)) (.node 48136328240 (.leaf 48032864880) (.leaf 48188059920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 49451790960 (.node 48587132880 (.node 48420852480 (.node 48357363600 (.leaf 48333555270) .empty) (.leaf 48479050620)) (.node 49119230160 (.leaf 48992252400) (.leaf 49390821480))) (.node 50283192960 (.node 50050400400 (.leaf 49992202260) (.leaf 50137697610)) (.node 50490119680 (.leaf 50316449040) (.leaf 50593583040))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 48297609360 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 46674908280 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 42201965520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16405749360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 51796344600 (.node 51255444240 (.node 51232270320 (.node 51147851040 (.leaf 50981570640) .empty) (.leaf 51235526160)) (.node 51580180080 (.leaf 51554598480) (.leaf 51679948320))) (.node 52199254800 (.node 52012509120 (.node 51912740880 (.leaf 51876926640) .empty) (.leaf 52067935920)) (.node 52549857360 (.leaf 52444838160) (.leaf 52843911120))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 53478799920 (.node 53257764560 (.node 53102569520 (.node 53050837840 (.leaf 52999106160) .empty) (.leaf 53154301200)) (.node 53419045680 (.leaf 53309496240) (.leaf 53454991590))) (.node 54113688720 (.node 53600486940 (.leaf 53542288800) (.leaf 53708569200)) (.node 54213279120 (.leaf 54201867720) (.leaf 54240666480))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 52947374480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 55715019360 (.node 55259133930 (.node 55113638580 (.node 55016641680 (.leaf 54657242640) .empty) (.leaf 55171836720)) (.node 55437885360 (.leaf 55404629280) (.leaf 55611556000))) (.node 56356962480 (.node 56103006960 (.leaf 55722073680) (.leaf 56269287360)) (.node 56676034800 (.leaf 56376880560) (.leaf 56701616400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58068810800 (.node 57189372240 (.node 57034177200 (.node 56998362960 (.leaf 56917780920) .empty) (.leaf 57133945440)) (.node 57643019280 (.leaf 57320691120) (.leaf 57965347440))) (.node 58430932560 (.node 58172274160 (.leaf 58120542480) (.leaf 58275737520)) (.node 58663725120 (.leaf 58600236240) (.leaf 58721923260))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 56801384640 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 54573227280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 60293273040 (.node 59694663600 (.node 59334715440 (.node 59323304040 (.leaf 59235125040) .empty) (.leaf 59362102800)) (.node 60138078000 (.leaf 59778678960) (.leaf 60235074900))) (.node 60836455680 (.node 60559321680 (.node 60526065600 (.leaf 60380570250) .empty) (.leaf 60732992320)) (.node 60958394640 (.leaf 60843510000) (.leaf 61224443280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 62255381760 (.node 61886064240 (.node 61797471120 (.node 61498316880 (.leaf 61478398800) .empty) (.leaf 61823052720)) (.node 62119799280 (.leaf 62039217240) (.leaf 62155613520))) (.node 62764455600 (.node 62310808560 (.leaf 62292550320) (.leaf 62442127440)) (.node 63190247120 (.leaf 63086783760) (.leaf 63241978800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 61390723680 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 64456151760 (.node 63843359580 (.node 63721672560 (.node 63552368880 (.leaf 63397173840) .empty) (.leaf 63785161440)) (.node 64173149040 (.leaf 63951441840) (.leaf 64444740360))) (.node 65356511220 (.node 64816099920 (.leaf 64483539120) (.leaf 65259514320)) (.node 65502006570 (.leaf 65414709360) (.leaf 65531105640))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 67007500560 (.node 66345879600 (.node 65964946320 (.node 65957892000 (.leaf 65750965280) .empty) (.leaf 66079830960)) (.node 66599835120 (.leaf 66512160000) (.leaf 66944489040))) (.node 67306148910 (.node 67241235600 (.leaf 67160653560) (.leaf 67277049840)) (.node 67563563760 (.leaf 67413986640) (.leaf 67885891920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 65647501920 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 63293710480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 58830005520 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 69114885840 (.node 68843108880 (.node 68415146800 (.node 68363415120 (.leaf 68311683440) .empty) (.leaf 68518610160)) (.node 68964795900 (.leaf 68906597760) (.leaf 69072878160))) (.node 69937536240 (.node 69577588080 (.node 69566176680 (.leaf 69294585360) .empty) (.leaf 69604975440)) (.node 70380950640 (.leaf 70371821520) (.leaf 70536145680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 72065925360 (.node 71201267280 (.node 71079328320 (.node 70872401600 (.leaf 70768938240) .empty) (.leaf 71086382640)) (.node 71633596320 (.leaf 71467315920) (.leaf 71721271440))) (.node 72427585230 (.node 72362671920 (.leaf 72282089880) (.leaf 72398486160)) (.node 72535422960 (.leaf 72464998320) (.leaf 72573080580))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 70623442890 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 73640046480 (.node 73381388080 (.node 73226193040 (.node 73174461360 (.leaf 73007328240) .empty) (.leaf 73329656400)) (.node 73484851440 (.leaf 73433119760) (.leaf 73536583120))) (.node 74194314480 (.node 74028034080 (.leaf 73964545200) (.leaf 74086232220)) (.node 74260826640 (.leaf 74236322160) (.leaf 74416021680))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76207818960 (.node 75572930160 (.node 75493257840 (.node 75191996880 (.leaf 75058972560) .empty) (.leaf 75502386960)) (.node 75993837920 (.leaf 75890374560) (.leaf 76200764640))) (.node 76755032640 (.node 76343707440 (.leaf 76322703600) (.leaf 76588752240)) (.node 77403526200 (.leaf 77093136120) (.leaf 77519922480))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 74687613000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 72685000080 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 78502824400 (.node 78128764560 (.node 77694516900 (.node 77656859280 (.leaf 77586434640) .empty) (.leaf 77806436400)) (.node 78347629360 (.leaf 78295897680) (.leaf 78451092720))) (.node 78761482800 (.node 78606287760 (.leaf 78554556080) (.leaf 78658019440)) (.node 79085981520 (.leaf 78773420880) (.leaf 79149470400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 80579481840 (.node 79537458000 (.node 79382262960 (.node 79315750800 (.leaf 79265866680) .empty) (.leaf 79498659240)) (.node 80180408880 (.leaf 79809049320) (.leaf 80313433200))) (.node 81011810880 (.node 80623823280 (.leaf 80614694160) (.leaf 80694366480)) (.node 81444139920 (.leaf 81329255280) (.leaf 81465143760))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79207668540 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82927872720 (.node 82641358800 (.node 82486163760 (.node 82214572440 (.leaf 81876468960) .empty) (.leaf 82524962520)) (.node 82707870960 (.leaf 82670457870) (.leaf 82815953220))) (.node 83572529040 (.node 83417334000 (.leaf 83250200880) (.leaf 83469065680)) (.node 83675992400 (.leaf 83624260720) (.leaf 83727724080))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 84620095560 (.node 84329104860 (.node 84207417840 (.node 83894857200 (.leaf 83882919120) .empty) (.leaf 84270906720)) (.node 84474600210 (.leaf 84437187120) (.leaf 84503699280))) (.node 85700918160 (.node 84930485640 (.leaf 84658894320) (.leaf 85434869520)) (.node 85815802800 (.leaf 85736130480) (.leaf 86133247200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 83779455760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81710188560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77549021550 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 68208220080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 50600637360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 11 29797447680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 78451092720 =
      [0, 12105213120, 12105213120, 16295479200, 16295479200, 32590958400, 32590958400, 47955267360, 47955267360, 56335799520, 57266969760, 57266969760, 58198140000, 58198140000, 63319576320, 63319576320, 93117024000, 93117024000, 107550162720, 123845641920, 123845641920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 11 78451092720 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 11 20 phases = true := by
  decide +kernel

theorem exactSample_59_11 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 11 (by decide) 29797447680 78451092720 phases ?_ phasesBound witnessGap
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
