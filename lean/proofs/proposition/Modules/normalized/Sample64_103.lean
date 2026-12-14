import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1319157840 (.node 734191920 (.node 517316800 (.node 465585120 (.leaf 150630480) .empty) (.leaf 643602960)) (.node 1112231120 (.leaf 775975200) (.leaf 1241560320))) (.node 2161645200 (.node 1862340480 (.leaf 1629547920) (.leaf 1895596560)) (.node 2327925600 (.leaf 2224462240) (.leaf 2427693840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3830495760 (.node 3026303280 (.node 2847232080 (.node 2819376560 (.leaf 2730021840) .empty) (.leaf 2948705760)) (.node 3336693360 (.leaf 3259095840) (.leaf 3724680960))) (.node 4456314720 (.node 4286121840 (.leaf 4190266080) (.leaf 4423058640)) (.node 4589339040 (.leaf 4526522000) (.leaf 4655851200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2483120640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5855628240 (.node 4960272240 (.node 4855387680 (.node 4779094320 (.leaf 4733448720) .empty) (.leaf 4930969680)) (.node 5121436320 (.leaf 5043838800) (.leaf 5587021440))) (.node 6233667440 (.node 6052606560 (.leaf 6031443600) (.leaf 6162876720)) (.node 6440594160 (.leaf 6362996640) (.leaf 6750984240))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 7073312400 (.node 7017032880 (.leaf 6983776800) (.leaf 7069542480)) (.node 7131917520 (.leaf 7087240160) (.leaf 7283081520))) (.node 7968668400 (.node 7837349520 (.leaf 7549130160) (.leaf 7940812880)) (.node 8147739600 (.leaf 8070142080) (.leaf 8535727200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6828581760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4722363360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9843799680 (.node 9407558160 (.node 8951932080 (.node 8914585680 (.leaf 8846117280) .empty) (.leaf 9186352560)) (.node 9647958320 (.leaf 9544494960) (.leaf 9777287520))) (.node 10109848320 (.node 10052406000 (.leaf 9976824000) (.leaf 10081708560)) (.node 10501531040 (.leaf 10242872640) (.leaf 10708457760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12253353840 (.node 11484432960 (.node 11251640400 (.node 11174042880 (.leaf 11152879920) .empty) (.leaf 11355103760)) (.node 12105213120 (.leaf 11950018080) (.leaf 12194748720))) (.node 12936615120 (.node 12570798240 (.leaf 12404517840) (.leaf 12670566480)) (.node 13036383360 (.leaf 12958785840) (.leaf 13050077040))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10941250320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14665931280 (.node 13657163520 (.node 13501968480 (.node 13353827760 (.leaf 13269175920) .empty) (.leaf 13543049520)) (.node 14004310320 (.leaf 13967553600) (.leaf 14307788880))) (.node 15098260320 (.node 14898723840 (.leaf 14769394640) (.leaf 14910976080)) (.node 15364308960 (.leaf 15231284640) (.leaf 15497333280))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17071454400 (.node 16373076720 (.node 16062686640 (.leaf 15959223280) (.leaf 16274316240)) (.node 16476540080 (.leaf 16420829040) (.leaf 16761064320))) (.node 17525954160 (.node 17316185040 (.leaf 17226649440) (.leaf 17374790160)) (.node 17678540880 (.leaf 17666368720) (.leaf 17692234560))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15829894080 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13062249200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8794385600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18623404800 (.node 18183685520 (.node 18157819680 (.node 18058051440 (.leaf 17792002800) .empty) (.leaf 18171513360)) (.node 18475264080 (.leaf 18324100080) (.leaf 18533869200))) (.node 19476977520 (.node 19373514160 (.leaf 18778599840) (.leaf 19429225200)) (.node 19575738000 (.leaf 19554575040) (.leaf 19787367600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21814032240 (.node 20951330400 (.node 20676211920 (.node 20646909360 (.leaf 20618769600) .empty) (.leaf 20751793920)) (.node 21184122960 (.leaf 21080659600) (.leaf 21542265360))) (.node 22307004720 (.node 21882500640 (.leaf 21845743920) (.leaf 22192890720)) (.node 22580878320 (.leaf 22496226480) (.leaf 22658475840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20485745280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23655305520 (.node 23279256000 (.node 22913439120 (.node 22891268400 (.leaf 22787805040) .empty) (.leaf 23179487760)) (.node 23596700400 (.leaf 23445536400) (.leaf 23641377760))) (.node 24365621280 (.node 23744841120 (.leaf 23711585040) (.leaf 23900036160)) (.node 24598413840 (.leaf 24494950480) (.leaf 24676011360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25873230240 (.node 25607181600 (.node 25141596480 (.leaf 24908803920) (.leaf 25348523200)) (.node 25768345680 (.leaf 25740205920) (.leaf 25797648240))) (.node 26202095920 (.node 26072766720 (.leaf 26006254560) (.leaf 26139278880)) (.node 26442496080 (.leaf 26305559280) (.leaf 26538351840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24697174320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22752409680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27909241360 (.node 27391924560 (.node 27055668640 (.node 27003936960 (.leaf 26935468560) .empty) (.leaf 27314327040)) (.node 27779912160 (.leaf 27702314640) (.leaf 27881385840))) (.node 28776741840 (.node 28400692320 (.leaf 28300924080) (.leaf 28566972720)) (.node 28866277440 (.leaf 28833021360) (.leaf 29021472480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29994426000 (.node 29687177520 (.node 29487057600 (.leaf 29409460080) (.leaf 29616386800)) (.node 29818610640 (.leaf 29797447680) (.leaf 29952642720))) (.node 30728617920 (.node 30577987440 (.leaf 30263032800) (.leaf 30593843280)) (.node 30889782000 (.leaf 30806215440) (.leaf 30919084560))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29099070000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31918446560 (.node 31323532240 (.node 31194203040 (.node 31127690880 (.leaf 31116605520) .empty) (.leaf 31260715200)) (.node 31426995600 (.leaf 31393739520) (.leaf 31659788160))) (.node 32513360880 (.node 32107466160 (.leaf 32019558480) (.leaf 32125373280)) (.node 32823750960 (.leaf 32590958400) (.leaf 32901348480))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33987713760 (.node 33522128640 (.node 33120032400 (.leaf 33030677680) (.leaf 33366933600)) (.node 33688409040 (.leaf 33625592000) (.leaf 33954457680))) (.node 34608493920 (.node 34453298880 (.leaf 34220506320) (.leaf 34530896400)) (.node 35074079040 (.leaf 34737823120) (.leaf 35115862320))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33002822160 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31070959920 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26898122160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17769832080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36515175840 (.node 36040520880 (.node 35699423760 (.node 35384469120 (.leaf 35332737440) .empty) (.leaf 35927651760)) (.node 36315639360 (.leaf 36238041840) (.leaf 36382151520))) (.node 37228902480 (.node 36781224480 (.leaf 36648200160) (.leaf 37140994800)) (.node 37634797200 (.leaf 37528611120) (.leaf 37945187280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 39607991280 (.node 39075894000 (.node 38643564960 (.node 38488369920 (.leaf 38435276880) .empty) (.leaf 38809845360)) (.node 39341942640 (.leaf 39109150080) (.leaf 39574735200))) (.node 40237298640 (.node 40040320320 (.leaf 39834915120) (.leaf 40195515360)) (.node 40505905440 (.leaf 40442416560) (.leaf 40738698000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 38241468720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 84337418880 (.node 83882919120 (.node 41769636480 (.node 41454982800 (.leaf 41437075680) .empty) (.leaf 41902660800)) (.node 84193309200 (.leaf 83995788240) (.leaf 84270906720))) (.node 84577212720 (.node 84470443200 (.leaf 84400235920) (.leaf 84503699280)) (.node 84736491840 (.leaf 84603467520) (.leaf 84995150240))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 86079525840 (.node 85590064560 (.node 85202076960 (.leaf 85184169840) (.leaf 85483878480)) (.node 85900454640 (.leaf 85667662080) (.leaf 85978052160))) (.node 86765112720 (.node 86443637280 (.leaf 86196736080) (.leaf 86598832320)) (.node 87064417440 (.leaf 87031161360) (.leaf 87297210000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 85096262160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 41049088080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 88693965360 (.node 88192566000 (.node 87995587680 (.node 87790182480 (.leaf 87563258640) .empty) (.leaf 88150782720)) (.node 88397683920 (.leaf 88283154960) (.leaf 88461172800))) (.node 89591879520 (.node 89392343040 (.leaf 89004355440) (.leaf 89410250160)) (.node 89857928160 (.leaf 89724903840) (.leaf 89990952480))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 91925673840 (.node 91254683520 (.node 90711500880 (.node 90323513280 (.leaf 90305606160) .empty) (.leaf 91021890960)) (.node 91565073600 (.leaf 91318172400) (.leaf 91720268640))) (.node 92651438880 (.node 92185853760 (.leaf 92152597680) (.leaf 92418646320)) (.node 93117024000 (.leaf 92684694960) (.leaf 93272219040))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 90217698480 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 95245413120 (.node 94531686480 (.node 94048194240 (.node 93815401680 (.leaf 93519120240) .empty) (.leaf 94125791760)) (.node 94979364480 (.leaf 94619594160) (.leaf 95112388800))) (.node 96554137680 (.node 95832937200 (.leaf 95444949600) (.leaf 96376119840)) (.node 96686509920 (.leaf 96644726640) (.leaf 97047110160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 98393655360 (.node 97806131280 (.node 97540082640 (.leaf 97229692560) (.leaf 97772875200)) (.node 98134996960 (.leaf 98072179920) (.leaf 98238460320))) (.node 98859240480 (.node 98729911280 (.leaf 98640556560) (.leaf 98757766800)) (.node 99169630560 (.leaf 98936838000) (.leaf 99247228080))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 97152095040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 93325312080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 87530002560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 100437056720 (.node 100233825120 (.node 99842142400 (.node 99741030480 (.leaf 99653122800) .empty) (.leaf 100100800800)) (.node 100333593360 (.leaf 100260079920) (.leaf 100366849440))) (.node 100643983440 (.node 100566385920 (.leaf 100499873760) (.leaf 100632898080)) (.node 100841504400 (.leaf 100689629040) (.leaf 100870806960))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 102144202160 (.node 101549287840 (.node 101182601520 (.node 101166745680 (.leaf 101031971040) .empty) (.leaf 101497556160)) (.node 101807946240 (.leaf 101766162960) (.leaf 101941978320))) (.node 102894311520 (.node 102351128880 (.leaf 102273531360) (.leaf 102661518960)) (.node 103193616240 (.leaf 102927567600) (.leaf 103359896640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 100954373520 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 104446261920 (.node 103980676800 (.node 103851347600 (.node 103761992880 (.leaf 103515091680) .empty) (.leaf 103879203120)) (.node 104291066880 (.leaf 104058274320) (.leaf 104368664400))) (.node 105318092880 (.node 104862466800 (.leaf 104756652000) (.leaf 105222237120)) (.node 105558493040 (.leaf 105455029680) (.leaf 105621310080))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 106153407360 (.node 105887358720 (.node 105765419760 (.leaf 105754334400) (.leaf 105811065360)) (.node 105992243280 (.leaf 105962940720) (.leaf 106075809840))) (.node 107084577600 (.node 106618992480 (.leaf 106412065760) (.leaf 107063414640)) (.node 107265638480 (.leaf 107162175120) (.leaf 107394967680))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 105687822240 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 103459664880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 108481332960 (.node 108105283440 (.node 108049003920 (.node 108015747840 (.leaf 107860552800) .empty) (.leaf 108101513520)) (.node 108163888560 (.leaf 108119211200) (.leaf 108315052560))) (.node 108946918080 (.node 108847149840 (.leaf 108581101200) (.leaf 108869320560)) (.node 109000639440 (.leaf 108972783920) (.leaf 109008179280))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 110576466000 (.node 109826356640 (.node 109453584240 (.leaf 109179710640) (.leaf 109567698240)) (.node 109946556720 (.leaf 109878088320) (.leaf 110218323600))) (.node 111008795040 (.node 110809258560 (.leaf 110679929360) (.leaf 110875770720)) (.node 111113679600 (.leaf 111084377040) (.leaf 111141819360))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 109102113120 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 113285324880 (.node 112387074800 (.node 112283611440 (.node 112184850960 (.leaf 111973221360) .empty) (.leaf 112331363760)) (.node 113137184160 (.leaf 112981989120) (.leaf 113226719760))) (.node 113968586160 (.node 113602769280 (.leaf 113436488880) (.leaf 113702537520)) (.node 114068354400 (.leaf 113990756880) (.leaf 114082048080))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 115339759920 (.node 114575020560 (.node 114385798800 (.leaf 114301146960) (.leaf 114533939520)) (.node 114999524640 (.leaf 114689134560) (.leaf 115284048880))) (.node 115930694880 (.node 115697902320 (.leaf 115486272720) (.leaf 115801365680)) (.node 116263255680 (.leaf 115942947120) (.leaf 116396280000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 114094220240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 111274843680 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 107782955280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 99635215680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 35206451280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 64 103 33522128640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (103 * (maximumGapScale / 10) : ℕ) 88461172800 =
      [0, 1163962800, 7449361920, 12338005680, 21416915520, 25141596480, 25141596480, 36548431920, 44696171520, 58896517680, 92418646320, 92418646320, 95910534720, 104291066880, 111740428800, 114766732080, 131527796400, 141537876480, 142701839280, 144331387200, 148288860720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 103 88461172800 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 64 103 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 64 103 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 64 103 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 64 103 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 64 103 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 64 103 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 64 103 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 64 103 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 64 103 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 64 103 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 64 103 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 64 103 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 64 103 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 64 103 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 64 103 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 64 103 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 64 103 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 64 103 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 64 103 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 64 103 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 64 103 20 phases = true := by
  decide +kernel

theorem exactSample_64_103 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((103 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 64 103 (by decide) 33522128640 88461172800 phases ?_ phasesBound witnessGap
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
