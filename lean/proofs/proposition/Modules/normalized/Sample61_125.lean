import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 872972100 (.node 447678000 (.node 232792560 (.node 183783600 (.leaf 166280400) .empty) (.leaf 387987600)) (.node 775975200 (.leaf 626749200) (.leaf 805820400))) (.node 1629547920 (.node 1474352880 (.node 1163962800 (.leaf 997682400) .empty) (.leaf 1496523600)) (.node 1776574800 (.leaf 1745944200) (.leaf 1798851600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2871108240 (.node 2645370000 (.node 2222110800 (.node 2010481200 (.leaf 1829084400) .empty) (.leaf 2433740400)) (.node 2764411650 (.leaf 2715913200) (.leaf 2826766800))) (.node 3658168800 (.node 3026303280 (.leaf 2909907000) (.leaf 3233230000)) (.node 3879876000 (.leaf 3782879100) (.leaf 3957473520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1810608800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4801346550 (.node 4423058640 (.node 4267863600 (.node 4208173200 (.leaf 4157010000) .empty) (.leaf 4387244400)) (.node 4655851200 (.leaf 4489570800) (.leaf 4785180400))) (.node 5664618960 (.node 5354228880 (.leaf 5302497200) (.leaf 5487253200)) (.node 6318655200 (.leaf 5819814000) (.leaf 6337130800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7216569360 (.node 6789783000 (.node 6750984240 (.node 6725118400 (.leaf 6692786100) .empty) (.leaf 6778371600)) (.node 7061374320 (.leaf 7052245200) (.leaf 7150057200))) (.node 7449361920 (.node 7332965640 (.leaf 7326118800) (.leaf 7371764400)) (.node 7711253550 (.leaf 7657650000) (.leaf 7759752000))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6504498000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4029102000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8846117280 (.node 8480300400 (.node 8359369200 (.node 8147739600 (.leaf 7968668400) .empty) (.leaf 8458129680)) (.node 8729721000 (.leaf 8570998800) (.leaf 8782628400))) (.node 9544494960 (.node 9182373200 (.node 8994258000 (.leaf 8979141600) .empty) (.leaf 9250441200)) (.node 9699690000 (.leaf 9602693100) (.leaf 9810543600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11550092400 (.node 10941250320 (.node 10766655900 (.node 10669659000 (.leaf 10242872640) .empty) (.leaf 10808226000)) (.node 11251640400 (.leaf 11140786800) (.leaf 11371021200))) (.node 12338005680 (.node 11729163600 (.leaf 11639628000) (.leaf 12027615600)) (.node 12609597000 (.leaf 12471030000) (.leaf 12658095450))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10217006800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14096882800 (.node 13579566000 (.node 13062249200 (.node 13036383360 (.leaf 12803590800) .empty) (.leaf 13468712400)) (.node 13734761040 (.leaf 13676562900) (.leaf 13801273200))) (.node 14614199600 (.node 14433138720 (.leaf 14300114400) (.leaf 14549535000)) (.node 14743528800 (.leaf 14708257200) (.leaf 14857642800))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15713497800 (.node 15405390000 (.node 15310587600 (.node 15131516400 (.leaf 14952445200) .empty) (.leaf 15343146000)) (.node 15554775600 (.leaf 15519504000) (.leaf 15679263600))) (.node 16528271760 (.node 16166150000 (.leaf 15829894080) (.leaf 16461759600)) (.node 16683466800 (.leaf 16586469900) (.leaf 16724307600))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14919886800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12674261600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7789597200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18892011600 (.node 17792002800 (.node 17604937350 (.node 17588771200 (.leaf 17459442000) .empty) (.leaf 17653435800)) (.node 18623404800 (.leaf 17925027120) (.leaf 18712940400))) (.node 19496376900 (.node 19321782480 (.node 19122246000 (.leaf 19011392400) .empty) (.leaf 19454806800)) (.node 20020160160 (.leaf 19593373800) (.leaf 20046026000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21416915520 (.node 21057145200 (.node 20563342800 (.node 20514844350 (.leaf 20452489200) .empty) (.leaf 20718537840)) (.node 21268774800 (.leaf 21080659600) (.leaf 21283891200))) (.node 21692034000 (.node 21533311800 (.leaf 21480404400) (.leaf 21649708080)) (.node 21804903120 (.leaf 21782732400) (.leaf 21903663600))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20408147760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23112975600 (.node 22605382800 (.node 22503280800 (.node 22473435600 (.leaf 22294364400) .empty) (.leaf 22551779250)) (.node 22891268400 (.leaf 22652506800) (.leaf 23046463440))) (.node 23484661200 (.node 23210787600 (.leaf 23201658480) (.leaf 23473249800)) (.node 23570246700 (.leaf 23512048560) (.leaf 23758534800))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25413187800 (.node 24598413840 (.node 24198174000 (.node 24032408400 (.leaf 23944377600) .empty) (.leaf 24443218800)) (.node 24908803920 (.leaf 24775779600) (.leaf 24960535600))) (.node 25773462000 (.node 25477852400 (.leaf 25461686250) (.leaf 25607181600)) (.node 25875788400 (.leaf 25839974160) (.leaf 25995169200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23925902000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22115293200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27436266000 (.node 27029802800 (.node 26480153700 (.node 26383156800 (.leaf 26233930800) .empty) (.leaf 26604864000)) (.node 27353125800 (.leaf 27236729520) (.leaf 27391924560))) (.node 28040922000 (.node 27617662800 (.leaf 27547119600) (.leaf 27829292400)) (.node 28323094800 (.leaf 28252551600) (.leaf 28433948400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29636283600 (.node 28840411600 (.node 28633484880 (.node 28517088600 (.leaf 28464181200) .empty) (.leaf 28766509200)) (.node 29390060700 (.leaf 29265350400) (.leaf 29487057600))) (.node 30079249200 (.node 29875045200 (.leaf 29815354800) (.leaf 30030240240)) (.node 30263032800 (.leaf 30096752400) (.leaf 30392362000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28452424000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31925836800 (.node 31426995600 (.node 31094434800 (.node 30909678800 (.leaf 30457026600) .empty) (.leaf 31271800560)) (.node 31672040400 (.leaf 31563932400) (.leaf 31837806000))) (.node 32358165840 (.node 32111679600 (.leaf 31944312400) (.leaf 32299967700)) (.node 32396964600 (.leaf 32385553200) (.leaf 32668555920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33966550800 (.node 33396778800 (.node 33217707600 (.node 32978946000 (.leaf 32823750960) .empty) (.leaf 33366933600)) (.node 33575850000 (.leaf 33463930500) (.leaf 33754921200))) (.node 34220506320 (.node 34087482000 (.leaf 34065311280) (.leaf 34178180400)) (.node 34389810000 (.leaf 34336902600) (.leaf 34586323200))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32757238800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30408528150 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26054859600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17226649440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35733657960 (.node 35355370050 (.node 35151676560 (.node 34813069200 (.leaf 34789554800) .empty) (.leaf 35306871600)) (.node 35462066640 (.leaf 35417725200) (.leaf 35617261680))) (.node 36373837500 (.node 36276840600 (.node 35850054240 (.leaf 35824188400) .empty) (.leaf 36341505200)) (.node 36747968400 (.leaf 36548431920) (.leaf 36799131600))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 38281443200 (.node 37893455600 (.node 37246809600 (.node 37157274000 (.leaf 36978202800) .empty) (.leaf 37553115600)) (.node 38078211600 (.leaf 37945187280) (.leaf 38265277050))) (.node 39145906800 (.node 38643564960 (.leaf 38410772400) (.leaf 38909613600)) (.node 39283744500 (.leaf 39186747600) (.leaf 39341942640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36858822000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 40464824400 (.node 40156716600 (.node 39917077200 (.node 39741015600 (.leaf 39704064400) .empty) (.leaf 40040320320)) (.node 40302211950 (.leaf 40190950800) (.leaf 40350710400))) (.node 40950327600 (.node 40559626800 (.leaf 40527068400) (.leaf 40738698000)) (.node 41256014800 (.leaf 41161957200) (.leaf 41320679400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 42807965200 (.node 42135453360 (.node 41773331600 (.node 41570100000 (.leaf 41437075680) .empty) (.leaf 42068941200)) (.node 42290648400 (.leaf 42193651500) (.leaf 42401502000))) (.node 43399184400 (.node 43212118950 (.leaf 42833831040) (.leaf 43260617400)) (.node 43842598800 (.leaf 43532208720) (.leaf 44141050800))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 41373586800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 39408454800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 45200555400 (.node 44928964080 (.node 44618574000 (.node 44499193200 (.leaf 44320122000) .empty) (.leaf 44729427600)) (.node 45061988400 (.leaf 45026982000) (.leaf 45103558500))) (.node 46267521300 (.node 46059670800 (.node 45653207600 (.leaf 45627341760) .empty) (.leaf 46170524400)) (.node 46619773200 (.leaf 46325719440) (.leaf 46687841200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48080617200 (.node 47299215600 (.node 47087586000 (.node 47024097120 (.leaf 46891072800) .empty) (.leaf 47140493400)) (.node 47722474800 (.leaf 47510845200) (.leaf 47901546000))) (.node 48420852480 (.node 48158960850 (.leaf 48110462400) (.leaf 48270222000)) (.node 48720157200 (.leaf 48544095600) (.leaf 48808840080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 46875956400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 49934004120 (.node 49145096000 (.node 49091842800 (.node 49080431400 (.leaf 49052718000) .empty) (.leaf 49119230160)) (.node 49551559200 (.leaf 49177428300) (.leaf 49817607840))) (.node 50515985520 (.node 50205595440 (.leaf 50050400400) (.leaf 50382961200)) (.node 51214363200 (.leaf 50567717200) (.leaf 51380643600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 52212045600 (.node 51912740880 (.node 51662041200 (.node 51602350800 (.leaf 51482970000) .empty) (.leaf 51713204400)) (.node 52087335300 (.leaf 51990338400) (.leaf 52119667600))) (.node 52960307400 (.node 52636984400 (.leaf 52500848400) (.leaf 52843911120)) (.node 53043447600 (.leaf 52999106160) (.leaf 53105802750))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51447155760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 48817969200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 44230586400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54093639600 (.node 53859733200 (.node 53648103600 (.node 53436474000 (.leaf 53309496240) .empty) (.leaf 53671618000)) (.node 54059605600 (.leaf 54041130000) (.leaf 54071362800))) (.node 54395861520 (.node 54282992400 (.node 54240666480 (.leaf 54124270200) .empty) (.leaf 54373690800)) (.node 54872532000 (.leaf 54706251600) (.leaf 54997242300))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56064208200 (.node 55637421840 (.node 55422536400 (.node 55243465200 (.leaf 55094239200) .empty) (.leaf 55482226800)) (.node 55792616880 (.leaf 55703934000) (.leaf 56015709750))) (.node 57034177200 (.node 56623366800 (.leaf 56516860400) (.leaf 56897240400)) (.node 114262348200 (.leaf 114213849750) (.leaf 114715000400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55064394000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 116105289300 (.node 115643127600 (.node 115232317200 (.node 115095380400 (.leaf 115077122160) .empty) (.leaf 115369254000)) (.node 115749634000 (.leaf 115731158400) (.leaf 115917001200))) (.node 116629072560 (.node 116473877520 (.leaf 116202286200) (.leaf 116562560400)) (.node 117023029200 (.leaf 116784267600) (.leaf 117172255200))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 118406761200 (.node 117983502000 (.node 117870632880 (.node 117560242800 (.leaf 117269252100) .empty) (.leaf 117892803600)) (.node 118142224200 (.leaf 118025827920) (.leaf 118195131600))) (.node 118956998160 (.node 118618390800 (.leaf 118594876400) (.leaf 118830020400)) (.node 119160691650 (.leaf 119112193200) (.leaf 119223046800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 117202100400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 114899756400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 120553290000 (.node 120082162200 (.node 119765646000 (.node 119629510000 (.leaf 119422583280) .empty) (.leaf 120054448800)) (.node 120179159100 (.leaf 120146826800) (.leaf 120353753520))) (.node 120819338640 (.node 120664143600 (.leaf 120604453200) (.leaf 120783524400)) (.node 120935734920 (.leaf 120885850800) (.leaf 120962595600))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 122992069200 (.node 122060898960 (.node 121750508880 (.node 121698777200 (.leaf 121358437200) .empty) (.leaf 121883533200)) (.node 122448886560 (.leaf 122216094000) (.leaf 122714935200))) (.node 123213776400 (.node 123121398400 (.leaf 123089066100) (.leaf 123147264240)) (.node 123509386000 (.leaf 123448525200) (.leaf 123546337200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 121052131200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 124364948400 (.node 124156032000 (.node 123996272400 (.node 123962038200 (.leaf 123845641920) .empty) (.leaf 124107533550)) (.node 124270146000 (.leaf 124185877200) (.leaf 124332390000))) (.node 125061336400 (.node 124755649200 (.leaf 124544019600) (.leaf 124967278800)) (.node 125178908400 (.leaf 125126001000) (.leaf 125242397280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 127017440550 (.node 126095970000 (.node 125940774960 (.node 125874262800 (.leaf 125578653200) .empty) (.leaf 125998973100)) (.node 126613286800 (.leaf 126206823600) (.leaf 126639152640))) (.node 127337530320 (.node 127204506000 (.leaf 127065939000) (.leaf 127239512400)) (.node 127946372400 (.leaf 127647920400) (.leaf 128035908000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 125375421600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 123722398800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 119267388240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 53154301200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34601439600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 125 34918884000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (125 * (maximumGapScale / 10) : ℕ) 15131516400 =
      [0, 0, 4655851200, 4655851200, 30263032800, 30263032800, 41902660800, 41902660800, 48886437600, 48886437600, 62853991200, 62853991200, 97772875200, 97772875200, 118724205600, 118724205600, 128035908000, 137347610400, 137347610400, 139675536000, 139675536000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 125 15131516400 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 125 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 125 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 125 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 125 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 125 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 125 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 125 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 125 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 125 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 125 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 125 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 125 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 125 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 125 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 125 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 125 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 125 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 125 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 125 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 125 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 125 20 phases = true := by
  decide +kernel

theorem exactSample_61_125 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((125 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 125 (by decide) 34918884000 15131516400 phases ?_ phasesBound witnessGap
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
