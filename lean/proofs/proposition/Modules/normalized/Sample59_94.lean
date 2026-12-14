import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 659578920 (.node 310390080 (.node 145495350 (.leaf 66512160) .empty) (.leaf 465585120)) (.node 798145920 (.leaf 787913280) (.leaf 823727520))) (.node 1448487040 (.node 1319157840 (.node 989368380 (.leaf 985944960) .empty) (.leaf 1396755360)) (.node 1862340480 (.leaf 1833241410) (.leaf 1978736760))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3112068960 (.node 2708858880 (.node 2581881120 (.node 2454903360 (.leaf 2327925600) .empty) (.leaf 2677114440)) (.node 2896974080 (.leaf 2793510720) (.leaf 3059559360))) (.node 3466022560 (.node 3336693360 (.leaf 3259095840) (.leaf 3414290880)) (.node 3666482820 (.leaf 3504140640) (.leaf 3791193120))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2200947840 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4914509600 (.node 4364860500 (.node 4345461120 (.node 3857705280 (.leaf 3832123680) .empty) (.leaf 4354590240)) (.node 4589339040 (.leaf 4423058640) (.leaf 4694649960))) (.node 5431826400 (.node 5336321760 (.leaf 5320972800) (.leaf 5354228880)) (.node 5696570880 (.leaf 5483558080) (.leaf 6052606560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 6932045120 (.node 6840519840 (.node 6712185480 (.leaf 6518191680) .empty) (.leaf 6850752480)) (.node 7041974940 (.leaf 6983776800) (.leaf 7371764400))) (.node 7885847970 (.node 7582386240 (.leaf 7501093600) (.leaf 7723235520)) (.node 8070142080 (.leaf 7914947040) (.leaf 8344717920))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6362996640 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3824449200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9112165920 (.node 8761465440 (.node 8634487680 (.node 8507509920 (.leaf 8380532160) .empty) (.leaf 8729721000)) (.node 9015420960 (.leaf 8888443200) (.leaf 9065216160))) (.node 9573594030 (.node 9518629120 (.node 9466897440 (.leaf 9389299920) .empty) (.leaf 9544494960)) (.node 9848916000 (.leaf 9843799680) (.leaf 9877055760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11353114080 (.node 10527396880 (.node 10417467060 (.node 10398067680 (.leaf 10340890560) .empty) (.leaf 10475665200)) (.node 10732962240 (.leaf 10553262720) (.leaf 10747256520))) (.node 11484432960 (.node 11388928320 (.leaf 11373579360) (.leaf 11406835440)) (.node 11639628000 (.leaf 11536164640) (.leaf 12105213120))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10087677600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13094581500 (.node 12870102960 (.node 12570798240 (.node 12544932400 (.leaf 12433861440) .empty) (.leaf 12764792040)) (.node 12903359040 (.leaf 12893126400) (.leaf 13036383360))) (.node 13775842080 (.node 13553700160 (.leaf 13501968480) (.leaf 13634992800)) (.node 14122748640 (.leaf 13792959180) (.leaf 14366626560))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14941049760 (.node 14665931280 (.node 14562467920 (.node 14433138720 (.leaf 14399882640) .empty) (.leaf 14588333760)) (.node 14782327560 (.leaf 14687094240) (.leaf 14814072000))) (.node 15571235680 (.node 15195005280 (.leaf 15068027520) (.leaf 15480705240)) (.node 15626200590 (.leaf 15597101520) (.leaf 15802506720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14397324480 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12415603200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8347276080 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17313946650 (.node 16605869280 (.node 16470073620 (.node 16140284160 (.leaf 15901522560) .empty) (.leaf 16528271760)) (.node 16799863080 (.leaf 16709332640) (.leaf 17144487360))) (.node 17588771200 (.node 17426185920 (.node 17405720640 (.leaf 17392929840) .empty) (.leaf 17569712160)) (.node 17961783840 (.leaf 17692234560) (.leaf 18157819680))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19687599360 (.node 19001692710 (.node 18909918720 (.node 18889453440 (.leaf 18726868160) .empty) (.leaf 18922709520)) (.node 19554575040 (.leaf 19088989920) (.leaf 19606306720))) (.node 20414116800 (.node 19845565740 (.leaf 19709770080) (.leaf 20175355200)) (.node 20513132640 (.leaf 20419233120) (.leaf 20640940320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18623404800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21623842240 (.node 21247611840 (.node 20993656320 (.node 20834934120 (.leaf 20744403680) .empty) (.leaf 21120634080)) (.node 21501567360 (.leaf 21374589600) (.leaf 21533311800))) (.node 21918314880 (.node 21727305600 (.leaf 21649708080) (.leaf 21855113280)) (.node 21954129120 (.leaf 21949012800) (.leaf 22192890720))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23478792480 (.node 23279256000 (.node 22761939200 (.node 22680646560 (.leaf 22522680180) .empty) (.leaf 22813670880)) (.node 23445536400 (.leaf 23412280320) (.leaf 23458327200))) (.node 23881777920 (.node 23641377760 (.leaf 23550847320) (.leaf 23744841120)) (.node 24676011360 (.leaf 24210426240) (.leaf 24779474720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22464482040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20718537840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25788242480 (.node 25190605440 (.node 24962525280 (.node 24942060000 (.leaf 24908803920) .empty) (.leaf 25054299270)) (.node 25568382840 (.leaf 25223758560) (.leaf 25762376640))) (.node 26227961760 (.node 25898172300 (.leaf 25839974160) (.leaf 25917571680)) (.node 26471839680 (.leaf 26466723360) (.leaf 26742045330))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27779912160 (.node 27427196160 (.node 27203473440 (.node 27173240640 (.leaf 26797010240) .empty) (.leaf 27300218400)) (.node 27585918360 (.leaf 27554173920) (.leaf 27681151680))) (.node 27970921440 (.node 27935107200 (.leaf 27805778000) (.leaf 27968363280)) (.node 28245497280 (.leaf 28001619360) (.leaf 28400692320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26771144400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29498142960 (.node 29273664420 (.node 28866277440 (.node 28814545760 (.leaf 28733253120) .empty) (.leaf 28943874960)) (.node 29464886880 (.leaf 29331862560) (.leaf 29475119520))) (.node 29934384480 (.node 29797447680 (.leaf 29603453880) (.leaf 29823313520)) (.node 30263032800 (.leaf 29952642720) (.leaf 30728617920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 31970178240 (.node 31620989400 (.node 30979317600 (.node 30961410480 (.leaf 30883812960) .empty) (.leaf 30994666560)) (.node 31950778860 (.leaf 31892580720) (.leaf 31961049120))) (.node 32483515680 (.node 32280568320 (.leaf 32027355360) (.leaf 32419427040)) (.node 32519329920 (.leaf 32491190160) (.leaf 32524446240))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 30832081280 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28592403840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24798533760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15896406240 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33606780480 (.node 33256080000 (.node 32901348480 (.node 32849616800 (.leaf 32823750960) .empty) (.leaf 32978946000)) (.node 33418665280 (.leaf 33303029760) (.leaf 33479802720))) (.node 34020969840 (.node 33860736000 (.node 33733758240 (.leaf 33638524920) .empty) (.leaf 33987713760)) (.node 34298103840 (.leaf 34023528000) (.leaf 34453298880))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35656060440 (.node 35384469120 (.node 34996481520 (.node 34918884000 (.leaf 34867152320) .empty) (.leaf 35326270980)) (.node 35517493440 (.leaf 35436200800) (.leaf 35527726080))) (.node 36199243080 (.node 36005249280 (.leaf 35850054240) (.leaf 36170144010)) (.node 36671675040 (.leaf 36315639360) (.leaf 36884687840))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34482397950 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 38013655680 (.node 37673595960 (.node 37047273120 (.node 37031924160 (.leaf 37014017040) .empty) (.leaf 37453736320)) (.node 37945187280 (.leaf 37778906880) (.leaf 38003385420))) (.node 38543796720 (.node 38510540640 (.leaf 38022784800) (.leaf 38536122240)) (.node 38902223360 (.leaf 38701763100) (.leaf 38953955040))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 39913342560 (.node 39648248640 (.node 39308686560 (.node 39256176960 (.leaf 39109150080) .empty) (.leaf 39574735200)) (.node 39691131480 (.leaf 39659387040) (.leaf 39786364800))) (.node 40505905440 (.node 40167298080 (.leaf 40040320320) (.leaf 40389509160)) (.node 41049088080 (.leaf 40971490560) (.leaf 41378877540))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 39031552560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 36936419520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43066623600 (.node 42222750570 (.node 42057855840 (.node 41570100000 (.leaf 41544518400) .empty) (.leaf 42135453360)) (.node 43033367520 (.leaf 42301733760) (.leaf 43048716480))) (.node 87596514720 (.node 86849532000 (.node 86831624880 (.leaf 86489282880) .empty) (.leaf 86864880960)) (.node 87762795120 (.leaf 87675497910) (.leaf 87840392640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 89603972640 (.node 88849160400 (.node 88515947520 (.node 88361404560 (.leaf 88353730080) .empty) (.leaf 88519370940)) (.node 89392343040 (.leaf 88926757920) (.leaf 89508739320))) (.node 90111883680 (.node 89857928160 (.leaf 89730950400) (.leaf 89984905920)) (.node 90249999840 (.leaf 90207117000) (.leaf 90323513280))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 88328148480 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 92119341600 (.node 91362126240 (.node 91196485380 (.node 91138287240 (.leaf 90866695920) .empty) (.leaf 91354451760)) (.node 91875463680 (.leaf 91387707840) (.leaf 91953061200))) (.node 92884231440 (.node 92850975360 (.leaf 92224652520) (.leaf 92866324320)) (.node 93013560640 (.leaf 92961828960) (.leaf 93226573440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 94568554080 (.node 94370522400 (.node 94048194240 (.node 93892999200 (.leaf 93728104470) .empty) (.leaf 94242188040)) (.node 94462047680 (.leaf 94380755040) (.leaf 94513779360))) (.node 95031096160 (.node 94901766960 (.leaf 94571977500) (.leaf 94979364480)) (.node 95444949600 (.leaf 95415850530) (.leaf 95874720480))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 93582609120 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 90789098400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 41382300960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 96642168480 (.node 96291468000 (.node 96164490240 (.node 96037512480 (.leaf 95910534720) .empty) (.leaf 96259723560)) (.node 96479583200 (.leaf 96418445760) (.leaf 96595218720))) (.node 97086749760 (.node 97048631680 (.node 96996900000 (.leaf 96919302480) .empty) (.leaf 97074497520)) (.node 97407058320 (.leaf 97373802240) (.leaf 97414732800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 98903581920 (.node 98005667760 (.node 97937199360 (.node 97928070240 (.leaf 97617680160) .empty) (.leaf 97947469620)) (.node 98277259080 (.leaf 98171948160) (.leaf 98497118720))) (.node 99066167200 (.node 98936838000 (.leaf 98918930880) (.leaf 99014435520)) (.node 99945605760 (.leaf 99635215680) (.leaf 100100800800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 97478821440 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 101305844640 (.node 100954373520 (.node 100566385920 (.node 100433361600 (.leaf 100423128960) .empty) (.leaf 100624584060)) (.node 101083702720 (.leaf 101031971040) (.leaf 101164995360))) (.node 101896629120 (.node 101497556160 (.leaf 101468457090) (.leaf 101652751200)) (.node 101929885200 (.leaf 101927327040) (.leaf 101963141280))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 102694775040 (.node 102344074560 (.node 102217096800 (.node 102118336320 (.leaf 102092470480) .empty) (.leaf 102312330120)) (.node 102598030080 (.leaf 102471052320) (.leaf 102647825280))) (.node 103127104080 (.node 103049506560 (.leaf 102971909040) (.leaf 103101238240)) (.node 103426408800 (.leaf 103156203150) (.leaf 103431525120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 102090119040 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 100294794600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 104707643040 (.node 104135871840 (.node 104058274320 (.node 104000076180 (.leaf 103980676800) .empty) (.leaf 104110006000)) (.node 104329865640 (.leaf 104315571360) (.leaf 104674489920))) (.node 104956188480 (.node 104873048280 (.leaf 104843949210) (.leaf 104935723200)) (.node 105118773760 (.leaf 104989444560) (.leaf 105222237120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 106485968160 (.node 106347401160 (.node 106127541520 (.node 106016470560 (.leaf 105998212320) .empty) (.leaf 106153407360)) (.node 106452712080 (.leaf 106439921280) (.leaf 106475735520))) (.node 107136309280 (.node 106677190620 (.leaf 106618992480) (.leaf 107084577600)) (.node 107375568300 (.leaf 107217601920) (.leaf 107705357760))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 105687822240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 108523658880 (.node 108248540400 (.node 108015747840 (.node 107982491760 (.leaf 107979933600) .empty) (.leaf 108170942880)) (.node 108364936680 (.leaf 108274406240) (.leaf 108396681120))) (.node 109063314360 (.node 108777614400 (.leaf 108650636640) (.leaf 108904592160)) (.node 109179710640 (.leaf 109153844800) (.leaf 109385115840))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 110896555770 (.node 110291941760 (.node 110052682740 (.node 109722893280 (.leaf 109484131680) .empty) (.leaf 110188478400)) (.node 110727096480 (.leaf 110343673440) (.leaf 110809258560))) (.node 111171380320 (.node 110988329760 (.leaf 110975538960) (.leaf 111008795040)) (.node 111544392960 (.leaf 111274843680) (.leaf 111740428800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 109479015360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 107949235680 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 103670286720 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 95877278640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 32794651890 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 94 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (94 * (maximumGapScale / 10) : ℕ) 111740428800 =
      [0, 0, 3724680960, 3724680960, 17226649440, 17226649440, 27003936960, 27003936960, 40505905440, 40505905440, 52611118560, 52611118560, 68441012640, 68441012640, 101031971040, 101031971040, 106153407360, 106153407360, 128035908000, 130363833600, 130363833600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 94 111740428800 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 94 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 94 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 94 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 94 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 94 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 94 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 94 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 94 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 94 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 94 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 94 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 94 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 94 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 94 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 94 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 94 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 94 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 94 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 94 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 94 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 94 20 phases = true := by
  decide +kernel

theorem exactSample_59_94 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((94 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 94 (by decide) 32590958400 111740428800 phases ?_ phasesBound witnessGap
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
