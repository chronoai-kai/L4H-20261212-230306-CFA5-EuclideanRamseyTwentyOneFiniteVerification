import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 428828400 (.node 193993800 (.node 145495350 (.node 105814800 (.leaf 68468400) .empty) (.leaf 166280400)) (.node 349188840 (.leaf 232792560) (.leaf 387987600))) (.node 646646000 (.node 543182640 (.leaf 447678000) (.leaf 581981400)) (.node 698377680 (.leaf 665121600) (.leaf 831402000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1522105200 (.node 1163962800 (.node 997682400 (.node 984891600 (.leaf 952333200) .empty) (.leaf 1027026000)) (.node 1422621200 (.leaf 1396755360) (.leaf 1496523600))) (.node 1629547920 (.node 1587222000 (.leaf 1551950400) (.leaf 1600448850)) (.node 1829084400 (.leaf 1711710000) (.leaf 1862340480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 905304400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2494206000 (.node 2198596400 (.node 2095133040 (.node 2059318800 (.leaf 2036934900) .empty) (.leaf 2161645200)) (.node 2433740400 (.leaf 2405523120) (.leaf 2473420950))) (.node 2756754000 (.node 2560718160 (.leaf 2521919400) (.leaf 2715913200)) (.node 2974571600 (.leaf 2909907000) (.leaf 2993047200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3724680960 (.node 3312817200 (.node 3233230000 (.node 3159327600 (.leaf 3068629200) .empty) (.leaf 3280258800)) (.node 3354951600 (.leaf 3325608000) (.leaf 3491888400))) (.node 3915147600 (.node 3850030800 (.leaf 3750546800) (.leaf 3879876000)) (.node 3957473520 (.leaf 3928374450) (.leaf 3981978000))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3026303280 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1939938000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4733448720 (.node 4397192800 (.node 4364860500 (.node 4267863600 (.leaf 4157010000) .empty) (.leaf 4387244400)) (.node 4489570800 (.leaf 4423058640) (.leaf 4526522000))) (.node 4888643760 (.node 4822131600 (.leaf 4761666000) (.leaf 4849845000)) (.node 4946841900 (.leaf 4924458000) (.leaf 4998193200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5608184400 (.node 5431826400 (.node 5354228880 (.node 5302497200 (.leaf 5237832600) .empty) (.leaf 5396554800)) (.node 5561155600 (.leaf 5487253200) (.leaf 5587021440))) (.node 5819814000 (.node 5653533600 (.leaf 5640742800) (.leaf 5682877200)) (.node 6078472400 (.leaf 6052606560) (.leaf 6177956400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5043838800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6725118400 (.node 6484935600 (.node 6285399120 (.node 6256300050 (.leaf 6243073200) .empty) (.leaf 6309903600)) (.node 6692786100 (.leaf 6595789200) (.leaf 6715170000))) (.node 6906179280 (.node 6789783000 (.leaf 6750984240) (.leaf 6817496400)) (.node 7089591600 (.leaf 7061374320) (.leaf 7100173080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7682154480 (.node 7326118800 (.node 7252383600 (.node 7216569360 (.leaf 7177770600) .empty) (.leaf 7274767500)) (.node 7535127600 (.leaf 7371764400) (.leaf 7565758200))) (.node 7889081200 (.node 7759752000 (.leaf 7724480400) (.leaf 7815178800)) (.node 7981459200 (.leaf 7914947040) (.leaf 8010802800))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7150057200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6207801600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4039635600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8729721000 (.node 8535727200 (.node 8406398000 (.node 8380532160 (.leaf 8314020000) .empty) (.leaf 8505882000)) (.node 8584225650 (.leaf 8570998800) (.leaf 8613324720))) (.node 9020711700 (.node 8923714800 (.leaf 8812861200) (.leaf 8969360400)) (.node 9053044000 (.leaf 9043095600) (.leaf 9078909840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9580309200 (.node 9417517200 (.node 9234104880 (.node 9205887600 (.leaf 9145422000) .empty) (.leaf 9389299920)) (.node 9505696200 (.leaf 9477982800) (.leaf 9544494960))) (.node 9810543600 (.node 9654044400 (.leaf 9602693100) (.leaf 9699690000)) (.node 9893683800 (.leaf 9863053200) (.leaf 10039179150))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9117708600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21184122960 (.node 10309384800 (.node 10217006800 (.node 10117522800 (.leaf 10087677600) .empty) (.leaf 10242872640)) (.node 21080659600 (.leaf 10475665200) (.leaf 21117610800))) (.node 21416915520 (.node 21242321100 (.leaf 21219937200) (.leaf 21339318000)) (.node 21480404400 (.leaf 21450171600) (.leaf 21567546000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22281573600 (.node 21782732400 (.node 21747726000 (.node 21727305600 (.leaf 21692034000) .empty) (.leaf 21757150800)) (.node 21882500640 (.leaf 21824302500) (.leaf 22115293200))) (.node 22447854000 (.node 22326922800 (.leaf 22294364400) (.leaf 22373951600)) (.node 22614134400 (.leaf 22580878320) (.leaf 22697274600))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21649708080 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10052406000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23210787600 (.node 23085262200 (.node 22891268400 (.node 22831578000 (.leaf 22780414800) .empty) (.leaf 23046463440)) (.node 23149926800 (.leaf 23133760650) (.leaf 23173441200))) (.node 23570246700 (.node 23408585200 (.leaf 23279256000) (.leaf 23445536400)) (.node 23744841120 (.leaf 23667243600) (.leaf 23778097200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24152228100 (.node 24055231200 (.node 23977633680 (.node 23925902000 (.leaf 23895471600) .empty) (.leaf 24019959600)) (.node 24085076400 (.leaf 24075651600) (.leaf 24110658000))) (.node 24654848400 (.node 24443218800 (.leaf 24210426240) (.leaf 24622290000)) (.node 24775779600 (.leaf 24701877200) (.leaf 24854029200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23808330000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25413187800 (.node 25159503600 (.node 25063998960 (.node 25025200200 (.leaf 24942060000) .empty) (.leaf 25108340400)) (.node 25300875600 (.leaf 25219194000) (.leaf 25374389040))) (.node 25538713200 (.node 25477852400 (.leaf 25461686250) (.leaf 25501366800)) (.node 25696717200 (.leaf 25607181600) (.leaf 25736510800))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 26305559280 (.node 26072766720 (.node 25898172300 (.leaf 25839974160) (.leaf 25995169200)) (.node 26136255600 (.leaf 26106022800) (.leaf 26253827600))) (.node 26480153700 (.node 26413002000 (.leaf 26383156800) (.leaf 26438583600)) (.node 26771144400 (.leaf 26538351840) (.leaf 26900473600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 25773462000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24908803920 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22736073360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8147739600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 27391924560 (.node 27181954800 (.node 27029802800 (.node 26982774000 (.leaf 26950215600) .empty) (.leaf 27103705200)) (.node 27269985600 (.leaf 27236729520) (.leaf 27353125800))) (.node 27602546400 (.node 27487429200 (.leaf 27436266000) (.leaf 27547119600)) (.node 27628801200 (.leaf 27617662800) (.leaf 27702314640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 28226097900 (.node 28024642800 (.node 27866638800 (.node 27829292400 (.leaf 27805778000) .empty) (.leaf 27935107200)) (.node 28101387600 (.leaf 28064436400) (.leaf 28167899760))) (.node 28464181200 (.node 28400692320 (.leaf 28323094800) (.leaf 28433948400)) (.node 28633484880 (.leaf 28581753200) (.leaf 28711082400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 27789611850 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 29293063800 (.node 29099070000 (.node 28854025200 (.node 28825196400 (.leaf 28808079300) .empty) (.leaf 28866277440)) (.node 29244565350 (.leaf 29228399200) (.leaf 29278141200))) (.node 29564655120 (.node 29409460080 (.leaf 29310699600) (.leaf 29509880400)) (.node 29681051400 (.leaf 29597911200) (.leaf 29719850160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 30392362000 (.node 30030240240 (.node 29930472000 (.node 29875045200 (.leaf 29815354800) .empty) (.leaf 29945588400)) (.node 30263032800 (.leaf 30157218000) (.leaf 30352568400))) (.node 30651020400 (.node 30495825360 (.leaf 30429313200) (.leaf 30554023500)) (.node 30761874000 (.leaf 30728617920) (.leaf 30792106800))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 29764191600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 28766509200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 31556324800 (.node 31136004900 (.node 31039008000 (.node 30961410480 (.leaf 30909678800) .empty) (.leaf 31094434800)) (.node 31181950800 (.leaf 31153122000) (.leaf 31426995600))) (.node 31638625200 (.node 31606066800 (.leaf 31572490950) (.leaf 31620989400)) (.node 31837806000 (.leaf 31737385680) (.leaf 31892580720))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 32407174800 (.node 32202970800 (.node 32092117200 (.node 32047775760 (.leaf 32008977000) .empty) (.leaf 32143280400)) (.node 32273514000 (.leaf 32258397600) (.leaf 32358165840))) (.node 32720287600 (.node 32590958400 (.leaf 32424678000) (.leaf 32680494000)) (.node 32823750960 (.leaf 32796363600) (.leaf 32881949100))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 31925836800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 33463930500 (.node 33237604400 (.node 33120032400 (.node 33089799600 (.leaf 33056543520) .empty) (.leaf 33217707600)) (.node 33366933600 (.leaf 33289336080) (.leaf 33422360400))) (.node 33910116240 (.node 33754921200 (.leaf 33481047600) (.leaf 33900416550)) (.node 33966550800 (.leaf 33948915000) (.leaf 34065311280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 34601439600 (.node 34420042800 (.node 34336902600 (.leaf 34220506320) (.leaf 34401567200)) (.node 34530896400 (.leaf 34471206000) (.leaf 34586323200))) (.node 34918884000 (.node 34735100400 (.leaf 34686091440) (.leaf 34752603600)) (.node 35048213200 (.leaf 35008419600) (.leaf 35124289200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 34104110040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 32978946000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 30889782000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 35694859200 (.node 35447958000 (.node 35384469120 (.node 35355370050 (.leaf 35306871600) .empty) (.leaf 35417725200)) (.node 35565530000 (.leaf 35545633200) (.leaf 35617261680))) (.node 35960324400 (.node 35791856100 (.leaf 35750286000) (.leaf 35808973200)) (.node 36228342150 (.leaf 36082846800) (.leaf 36238041840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 36858822000 (.node 36729492800 (.node 36548431920 (.node 36393236880 (.leaf 36294476400) .empty) (.leaf 36664828200)) (.node 36767530800 (.leaf 36747968400) (.leaf 36799131600))) (.node 37246809600 (.node 36929365200 (.leaf 36914248800) (.leaf 37080529200)) (.node 37376138800 (.leaf 37336345200) (.leaf 37452214800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 36276840600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 38078211600 (.node 37775883600 (.node 37712394720 (.node 37683295650 (.leaf 37634797200) .empty) (.leaf 37745650800)) (.node 37893455600 (.leaf 37873558800) (.leaf 38022784800))) (.node 38410772400 (.node 38152114000 (.leaf 38119781700) (.leaf 38288250000)) (.node 38604766200 (.leaf 38565967440) (.leaf 38701763100))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 39257290800 (.node 39057418400 (.node 38928089200 (.node 38876357520 (.leaf 38743333200) .empty) (.leaf 38992753800)) (.node 39186747600 (.leaf 39095456400) (.leaf 39242174400))) (.node 39574735200 (.node 39408454800 (.leaf 39341942640) (.leaf 39513474000)) (.node 39704064400 (.leaf 39664270800) (.leaf 39780140400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 38721162480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 37479602160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 40273112880 (.node 40073576400 (.node 40011221250 (.node 39962722800 (.leaf 39892179600) .empty) (.leaf 40040320320)) (.node 40201484400 (.leaf 40103809200) (.leaf 40221381200))) (.node 40544704200 (.node 40447707300 (.leaf 40406137200) (.leaf 40480039600)) (.node 40855094280 (.leaf 40738698000) (.leaf 40893893040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 41514673200 (.node 41256014800 (.node 41071258800 (.node 41049088080 (.leaf 41029688700) .empty) (.leaf 41204283120)) (.node 41320679400 (.leaf 41275911600) (.leaf 41423382000))) (.node 41736380400 (.node 41585216400 (.leaf 41570100000) (.leaf 41669868240)) (.node 41902660800 (.leaf 41841399600) (.leaf 41992196400))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 40932691800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 42529410000 (.node 42339146850 (.node 42220105200 (.node 42135453360 (.leaf 42068941200) .empty) (.leaf 42290648400)) (.node 42431734800 (.leaf 42368245920) (.leaf 42484642200))) (.node 42775632900 (.node 42601038480 (.leaf 42549306800) (.leaf 42734062800)) (.node 42872629800 (.leaf 42807965200) (.leaf 42911428560))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 43648605000 (.node 43399184400 (.node 43260617400 (.leaf 43221818640) (.leaf 43357614300)) (.node 43583940400 (.leaf 43532208720) (.leaf 43603837200))) (.node 43913142000 (.node 43794100350 (.leaf 43751307600) (.leaf 43842598800)) (.node 44064306000 (.leaf 43997793840) (.leaf 44230586400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 43066623600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 42031990000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 39807527760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 35151676560 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 26916639750 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 29 5 13191578400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 31039008000 =
      [0, 0, 775975200, 2715913200, 7371764400, 9311702400, 12415603200, 13579566000, 14743528800, 15131516400, 15519504000, 18235417200, 31426995600, 31426995600, 35306871600, 41902660800, 45782536800, 57810152400, 59750090400, 61302040800, 63241978800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 5 31039008000 = 13191578400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 29 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 29 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 29 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 29 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 29 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 29 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 29 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 29 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 29 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 29 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 29 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 29 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 29 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 29 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 29 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 29 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 29 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 29 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 29 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 29 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 29 5 20 phases = true := by
  decide +kernel

theorem exactSample_29_5 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((13191578400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 29 5 (by decide) 13191578400 31039008000 phases ?_ phasesBound witnessGap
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
