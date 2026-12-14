import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 831402000 (.node 465585120 (.node 358142400 (.leaf 0) (.leaf 387987600)) (.node 665121600 (.leaf 581981400) (.leaf 775975200))) (.node 1163962800 (.node 997682400 (.leaf 931170240) (.leaf 1095494400)) (.node 1269777600 (.leaf 1253498400) (.leaf 1551950400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2793510720 (.node 2327925600 (.node 2148854400 (.leaf 2116296000) (.leaf 2182430250)) (.node 2601799200 (.leaf 2560718160) (.leaf 2660486400))) (.node 3259095840 (.node 3044210400 (.leaf 2993047200) (.leaf 3200897700)) (.node 3491888400 (.leaf 3325608000) (.leaf 3658168800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5043838800 (.node 4190266080 (.node 4020962400 (.leaf 3879876000) (.leaf 4073869800)) (.node 4655851200 (.leaf 4219365150) (.leaf 4867480800))) (.node 5487253200 (.node 5320972800 (.leaf 5237832600) (.leaf 5431826400)) (.node 5653533600 (.leaf 5587021440) (.leaf 5751345600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6518191680 (.node 5925628800 (.leaf 5909349600) (.leaf 6207801600)) (.node 6804705600 (.leaf 6772147200) (.leaf 6838281450))) (.node 7648898400 (.node 7257650400 (.leaf 7216569360) (.leaf 7449361920)) (.node 7759752000 (.leaf 7700061600) (.leaf 7856748900))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5819814000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3724680960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8729721000 (.node 8438730300 (.node 8314020000 (.leaf 8147739600) (.leaf 8380532160)) (.node 8595417600 (.leaf 8535727200) (.leaf 8676813600))) (.node 9523332000 (.node 8900892000 (.leaf 8846117280) (.leaf 9311702400)) (.node 9777287520 (.leaf 9699690000) (.leaf 9893683800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10863652800 (.node 10407196800 (.node 10242872640 (.leaf 10143104400) (.leaf 10309384800)) (.node 10565200800 (.leaf 10475665200) (.leaf 10581480000))) (.node 11494132650 (.node 11427998400 (.leaf 11174042880) (.leaf 11460556800)) (.node 11872420560 (.leaf 11639628000) (.leaf 12105213120))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10087677600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13036383360 (.node 12512600100 (.node 12355912800 (.leaf 12304749600) (.leaf 12415603200)) (.node 12637310400 (.leaf 12570798240) (.leaf 12969871200))) (.node 13332664800 (.node 13152779640 (.leaf 13094581500) (.leaf 13251268800)) (.node 13501968480 (.leaf 13385572200) (.leaf 13556743200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15063048000 (.node 14743528800 (.node 14433138720 (.leaf 14179183200) (.leaf 14549535000)) (.node 14898723840 (.leaf 14798955600) (.leaf 14965236000))) (.node 15713497800 (.node 15297796800 (.leaf 15131516400) (.leaf 15519504000)) (.node 16083849600 (.leaf 15829894080) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13967553600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12221609400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7981459200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16960600800 (.node 16706289600 (.node 16295479200 (.leaf 16149983850) (.leaf 16528271760)) (.node 16877460600 (.leaf 16761064320) (.leaf 16930368000))) (.node 17226649440 (.node 17071454400 (.leaf 17011764000) (.leaf 17168451300)) (.node 17625722400 (.leaf 17293161600) (.leaf 17692234560))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18768900150 (.node 18041423400 (.node 17958283200 (.leaf 17907120000) (.leaf 17988516000)) (.node 18212594400 (.leaf 18157819680) (.leaf 18623404800))) (.node 19205386200 (.node 18835034400 (.leaf 18802476000) (.leaf 19088989920)) (.node 19621087200 (.leaf 19399380000) (.leaf 19787367600))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17750432700 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 40738698000 (.node 40156716600 (.node 40040320320 (.leaf 40011221250) (.leaf 40122482400)) (.node 40350710400 (.leaf 40209624000) (.leaf 40572417600))) (.node 41056142400 (.node 40971490560 (.leaf 40904978400) (.leaf 41029688700)) (.node 41237539200 (.leaf 41186376000) (.leaf 41437075680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 42960808800 (.node 41902660800 (.node 41628787200 (.leaf 41611670100) (.leaf 41669868240)) (.node 42114290400 (.leaf 42081732000) (.leaf 42368245920))) (.node 43299416160 (.node 43066623600 (.leaf 42977088000) (.leaf 43232904000)) (.node 43454611200 (.leaf 43399184400) (.leaf 43565464800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 41570100000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 39691131480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 44778333600 (.node 44230586400 (.node 43765001280 (.leaf 43731745200) (.leaf 43872444000)) (.node 44667072450 (.leaf 44618574000) (.leaf 44696171520))) (.node 45394549200 (.node 44865475200 (.leaf 44812567800) (.leaf 45006561600)) (.node 45627341760 (.leaf 45560829600) (.leaf 45685539900))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 46737583200 (.node 46267521300 (.node 45893390400 (.leaf 45782536800) (.leaf 46225951200)) (.node 46325719440 (.leaf 46284638400) (.leaf 46558512000))) (.node 47632939200 (.node 47024097120 (.leaf 46770141600) (.leaf 47616660000)) (.node 47927880000 (.leaf 47722474800) (.leaf 47955267360))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 45711993600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 49274425200 (.node 48387596400 (.node 48221316000 (.leaf 48110462400) (.leaf 48304456200)) (.node 48528295200 (.leaf 48420852480) (.leaf 48886437600))) (.node 49434184800 (.node 49352022720 (.leaf 49322923650) (.leaf 49423651200)) (.node 49521326400 (.leaf 49468419000) (.leaf 49584815280))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 50881802400 (.node 50341391100 (.node 50216680800 (.leaf 50050400400) (.leaf 50283192960)) (.node 50438388000 (.leaf 50367844800) (.leaf 50549241600))) (.node 51393434400 (.node 50981570640 (.leaf 50923372500) (.leaf 51214363200)) (.node 51941839950 (.leaf 51679948320) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 49662412800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 48055035600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 43648605000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16116408000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 52877167200 (.node 52583731200 (.node 52288790400 (.leaf 52272511200) (.leaf 52378326000)) (.node 52710886800 (.leaf 52611118560) (.leaf 52766313600))) (.node 53119029600 (.node 53043447600 (.leaf 52960307400) (.leaf 53076703680)) (.node 53209728000 (.leaf 53184146400) (.leaf 53542288800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 54706251600 (.node 54090036000 (.node 54007873920 (.leaf 53978774850) (.leaf 54079502400)) (.node 54240666480 (.leaf 54177177600) (.leaf 54318264000))) (.node 55023696000 (.node 54939044160 (.leaf 54872532000) (.leaf 54997242300)) (.node 55205092800 (.leaf 55094239200) (.leaf 55537653600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 53930276400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 56801384640 (.node 56335799520 (.node 55733277600 (.leaf 55637421840) (.leaf 55870214400)) (.node 56597691150 (.leaf 56452195800) (.leaf 56646189600))) (.node 57239582400 (.node 56944641600 (.leaf 56928362400) (.leaf 57034177200)) (.node 57533018400 (.leaf 57266969760) (.leaf 57616158600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58833028800 (.node 57865579200 (.node 57774880800 (.leaf 57732554880) (.leaf 57839997600)) (.node 58663725120 (.leaf 58198140000) (.leaf 58735353600))) (.node 59528383200 (.node 58974115200 (.leaf 58896517680) (.leaf 59362102800)) (.node 59630709600 (.leaf 59594895360) (.leaf 59653093500))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 57699298800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 55579223700 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 61108047000 (.node 60235074900 (.node 59860944000 (.leaf 59750090400) (.leaf 60193504800)) (.node 60389128800 (.leaf 60293273040) (.leaf 60526065600))) (.node 61584213600 (.node 61302040800 (.leaf 61253542350) (.leaf 61457235840)) (.node 61690028400 (.leaf 61600492800) (.leaf 61895433600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 62687710800 (.node 62388406080 (.node 62272009800 (.leaf 62188869600) (.leaf 62355150000)) (.node 62495848800 (.leaf 62430732000) (.leaf 62521430400))) (.node 63538675200 (.node 63319576320 (.leaf 62853991200) (.leaf 63391204800)) (.node 63629966400 (.leaf 63552368880) (.leaf 64017954000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 61922820960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 64949124240 (.node 64405941600 (.node 64308944700 (.leaf 64286560800) (.leaf 64335398400)) (.node 64849356000 (.leaf 64516795200) (.leaf 64890926100))) (.node 65763898200 (.node 65181916800 (.leaf 65044980000) (.leaf 65647501920)) (.node 66113087040 (.leaf 65909393550) (.leaf 66229483320))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 67343562000 (.node 67011001200 (.node 66733867200 (.leaf 66578672160) (.leaf 66927861000)) (.node 67151700000 (.leaf 67086583200) (.leaf 67177281600))) (.node 68194526400 (.node 67975427520 (.leaf 67509842400) (.leaf 68047056000)) (.node 68285817600 (.leaf 68208220080) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 66240064800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 64250746560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 59679547200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 69546777300 (.node 68991249600 (.node 68906597760 (.leaf 68673805200) (.leaf 68942412000)) (.node 69172646400 (.leaf 69061792800) (.leaf 69505207200))) (.node 70303353120 (.node 69700831200 (.leaf 69604975440) (.leaf 69837768000)) (.node 70565244750 (.leaf 70419749400) (.leaf 70768938240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 71833132800 (.node 71583712200 (.node 71344072800 (.leaf 71234523360) (.leaf 71389718400)) (.node 71742434400 (.leaf 71666852400) (.leaf 71807551200))) (.node 72850377600 (.node 72165693600 (.leaf 71999413200) (.leaf 72702907200)) (.node 72941668800 (.leaf 72864071280) (.leaf 73184161050))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 70895916000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74202628500 (.node 73717644000 (.node 73598263200 (.leaf 73562448960) (.leaf 73647100800)) (.node 74105631600 (.leaf 73828497600) (.leaf 74161058400))) (.node 74959204320 (.node 74784609900 (.leaf 74493619200) (.leaf 74826180000)) (.node 75269594400 (.leaf 75075600600) (.leaf 75424789440))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76655264400 (.node 76123167120 (.node 75999924000 (.leaf 75890374560) (.leaf 76045569600)) (.node 76398285600 (.leaf 76239563400) (.leaf 76488984000))) (.node 77506228800 (.node 77244804000 (.leaf 76821544800) (.leaf 77358758400)) (.node 77597520000 (.leaf 77519922480) (.leaf 77752715040))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75657582000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 73329656400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 78761482800 (.node 78302952000 (.node 78218300160 (.leaf 77985507600) (.leaf 78254114400)) (.node 78484348800 (.leaf 78373495200) (.leaf 78567489000))) (.node 79440461100 (.node 78858479700 (.leaf 78816909600) (.leaf 79149470400)) (.node 79498659240 (.leaf 79482031200) (.leaf 79615055520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 80895414600 (.node 80313433200 (.node 80044826400 (.leaf 79925445600) (.leaf 80080640640)) (.node 80655775200 (.leaf 80546225760) (.leaf 80779018320))) (.node 81477396000 (.node 81144835200 (.leaf 81054136800) (.leaf 81311115600)) (.node 81900655200 (.leaf 81643676400) (.leaf 82014609600))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79731451800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82958803200 (.node 82495863450 (.node 82253371200 (.leaf 82175773680) (.leaf 82408566240)) (.node 82874151360 (.leaf 82641358800) (.leaf 82909965600))) (.node 83417334000 (.node 83223340200 (.leaf 83029346400) (.leaf 83339736480)) (.node 83514330900 (.leaf 83472760800) (.leaf 83805321600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85202076960 (.node 84581296800 (.node 84270906720 (.leaf 84137882400) (.leaf 84387303000)) (.node 84969284400 (.leaf 84700677600) (.leaf 85114779750))) (.node 85709988000 (.node 85434869520 (.leaf 85311626400) (.leaf 85551265800)) (.node 86133247200 (.leaf 85966966800) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 84096312300 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 82059377400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77840012250 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 68528309850 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 51990338400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 10 27159132000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 78761482800 =
      [0, 1551950400, 8147739600, 14743528800, 17071454400, 19787367600, 31426995600, 33366933600, 41126685600, 42290648400, 45782536800, 46170524400, 46558512000, 51602350800, 51602350800, 78761482800, 83805321600, 98548850400, 107084577600, 111352441200, 130751821200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 10 78761482800 = 27159132000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 10 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 10 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 10 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 10 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 10 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 10 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 10 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 10 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 10 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 10 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 10 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 10 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 10 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 10 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 10 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 10 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 10 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 10 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 10 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 10 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 10 20 phases = true := by
  decide +kernel

theorem exactSample_57_10 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((27159132000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 10 (by decide) 27159132000 78761482800 phases ?_ phasesBound witnessGap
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
