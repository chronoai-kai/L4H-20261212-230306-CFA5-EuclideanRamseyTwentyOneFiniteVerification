import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 997682400 (.node 581981400 (.node 232792560 (.node 166280400 (.leaf 105814800) .empty) (.leaf 543182640)) (.node 905304400 (.leaf 665121600) (.leaf 984891600))) (.node 1829084400 (.node 1551950400 (.node 1396755360 (.leaf 1163962800) .empty) (.leaf 1711710000)) (.node 1939938000 (.leaf 1862340480) (.leaf 2036934900))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3312817200 (.node 2909907000 (.node 2494206000 (.node 2433740400 (.leaf 2198596400) .empty) (.leaf 2560718160)) (.node 3068629200 (.leaf 2993047200) (.leaf 3233230000))) (.node 3879876000 (.node 3491888400 (.leaf 3325608000) (.leaf 3724680960)) (.node 4039635600 (.leaf 3981978000) (.leaf 4157010000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2059318800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5237832600 (.node 4761666000 (.node 4397192800 (.node 4387244400 (.leaf 4364860500) .empty) (.leaf 4526522000)) (.node 4888643760 (.leaf 4822131600) (.leaf 4998193200))) (.node 5587021440 (.node 5431826400 (.leaf 5396554800) (.leaf 5561155600)) (.node 5653533600 (.leaf 5640742800) (.leaf 5819814000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7089591600 (.node 6692786100 (.node 6484935600 (.node 6309903600 (.leaf 6207801600) .empty) (.leaf 6595789200)) (.node 6725118400 (.leaf 6715170000) (.leaf 6906179280))) (.node 7565758200 (.node 7216569360 (.leaf 7150057200) (.leaf 7326118800)) (.node 7759752000 (.leaf 7724480400) (.leaf 7889081200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6052606560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4267863600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9053044000 (.node 8535727200 (.node 8314020000 (.node 8147739600 (.leaf 7981459200) .empty) (.leaf 8380532160)) (.node 8923714800 (.leaf 8812861200) (.leaf 9043095600))) (.node 9544494960 (.node 9417517200 (.leaf 9234104880) (.leaf 9477982800)) (.node 10052406000 (.leaf 9654044400) (.leaf 10087677600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11140786800 (.node 10641945600 (.node 10309384800 (.node 10242872640 (.leaf 10217006800) .empty) (.leaf 10475665200)) (.node 10863652800 (.leaf 10708457760) (.leaf 11088277200))) (.node 11745442800 (.node 11371021200 (.leaf 11251640400) (.leaf 11562030480)) (.node 11872420560 (.leaf 11805908400) (.leaf 11898286400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10117522800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12969871200 (.node 12570798240 (.node 12445448400 (.node 12415603200 (.leaf 12380331600) .empty) (.leaf 12544932400)) (.node 12803590800 (.leaf 12637310400) (.leaf 12940527600))) (.node 13385572200 (.node 13191578400 (.leaf 13036383360) (.leaf 13269175920)) (.node 13579566000 (.leaf 13416202800) (.leaf 13698946800))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14898723840 (.node 14708257200 (.node 14226212000 (.node 14200346160 (.leaf 14133834000) .empty) (.leaf 14258544300)) (.node 14773374000 (.leaf 14743528800) (.leaf 14872858000))) (.node 15343146000 (.node 15268453200 (.leaf 15131516400) (.leaf 15297796800)) (.node 15519504000 (.leaf 15364308960) (.leaf 15597101520))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13889956080 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11981970000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7914947040 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17071454400 (.node 16528271760 (.node 16217881680 (.node 16026872400 (.leaf 15907491600) .empty) (.leaf 16461759600)) (.node 16586469900 (.leaf 16554137600) (.leaf 17036182800))) (.node 17459442000 (.node 17200783600 (.leaf 17101299600) (.leaf 17226649440)) (.node 17625722400 (.leaf 17596378800) (.leaf 17671071600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19088989920 (.node 18545807280 (.node 18194576400 (.node 18041423400 (.leaf 17958283200) .empty) (.leaf 18235417200)) (.node 18856197360 (.leaf 18789685200) (.leaf 18914395500))) (.node 19454806800 (.node 19399380000 (.leaf 19364108400) (.leaf 19429225200)) (.node 19554575040 (.leaf 19528709200) (.leaf 19787367600))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17925027120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20882862000 (.node 20369349000 (.node 20252952720 (.node 19998997200 (.leaf 19953648000) .empty) (.leaf 20286208800)) (.node 20522502000 (.leaf 20503652400) (.leaf 20563342800))) (.node 21416915520 (.node 21184122960 (.leaf 21117610800) (.leaf 21242321100)) (.node 21727305600 (.leaf 21692034000) (.leaf 21757150800))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22891268400 (.node 22580878320 (.node 22281573600 (.node 22115293200 (.leaf 21882500640) .empty) (.leaf 22326922800)) (.node 22697274600 (.leaf 22614134400) (.leaf 22831578000))) (.node 23570246700 (.node 23279256000 (.leaf 23210787600) (.leaf 23445536400)) (.node 23744841120 (.leaf 23667243600) (.leaf 23925902000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21782732400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19924304400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24942060000 (.node 24210426240 (.node 24085076400 (.node 24055231200 (.leaf 24019959600) .empty) (.leaf 24110658000)) (.node 24654848400 (.leaf 24443218800) (.leaf 24908803920))) (.node 25300875600 (.node 25159503600 (.leaf 25025200200) (.leaf 25219194000)) (.node 25607181600 (.leaf 25538713200) (.leaf 25773462000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26982774000 (.node 26438583600 (.node 26383156800 (.node 26253827600 (.leaf 26072766720) .empty) (.leaf 26413002000)) (.node 26771144400 (.leaf 26538351840) (.leaf 26900473600))) (.node 27487429200 (.node 27269985600 (.leaf 27236729520) (.leaf 27353125800)) (.node 27602546400 (.leaf 27547119600) (.leaf 27617662800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25995169200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 28825196400 (.node 28400692320 (.node 28101387600 (.node 27935107200 (.leaf 27866638800) .empty) (.leaf 28323094800)) (.node 28711082400 (.leaf 28581753200) (.leaf 28766509200))) (.node 29310699600 (.node 29099070000 (.leaf 28866277440) (.leaf 29228399200)) (.node 29597911200 (.leaf 29564655120) (.leaf 29681051400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30909678800 (.node 30429313200 (.node 29945588400 (.node 29930472000 (.leaf 29875045200) .empty) (.leaf 30263032800)) (.node 30728617920 (.leaf 30651020400) (.leaf 30889782000))) (.node 31153122000 (.node 31094434800 (.leaf 31039008000) (.leaf 31136004900)) (.node 31638625200 (.leaf 31556324800) (.leaf 31892580720))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29815354800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27628801200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23977633680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15713497800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33056543520 (.node 32273514000 (.node 32202970800 (.node 32143280400 (.leaf 32008977000) .empty) (.leaf 32258397600)) (.node 32590958400 (.leaf 32407174800) (.leaf 32978946000))) (.node 33463930500 (.node 33366933600 (.node 33237604400 (.leaf 33217707600) .empty) (.leaf 33422360400)) (.node 33910116240 (.leaf 33481047600) (.leaf 33966550800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35306871600 (.node 34586323200 (.node 34471206000 (.node 34401567200 (.leaf 34336902600) .empty) (.leaf 34530896400)) (.node 34735100400 (.leaf 34601439600) (.leaf 34918884000))) (.node 35694859200 (.node 35545633200 (.leaf 35384469120) (.leaf 35565530000)) (.node 35791856100 (.leaf 35750286000) (.leaf 35808973200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34220506320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 36929365200 (.node 36767530800 (.node 36664828200 (.node 36548431920 (.leaf 36294476400) .empty) (.leaf 36729492800)) (.node 36858822000 (.leaf 36799131600) (.leaf 36914248800))) (.node 37712394720 (.node 37479602160 (.leaf 37246809600) (.leaf 37634797200)) (.node 37893455600 (.leaf 37873558800) (.leaf 38022784800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 39186747600 (.node 38928089200 (.node 38743333200 (.node 38565967440 (.leaf 38119781700) .empty) (.leaf 38876357520)) (.node 39057418400 (.leaf 38992753800) (.leaf 39095456400))) (.node 39574735200 (.node 39257290800 (.leaf 39242174400) (.leaf 39513474000)) (.node 39962722800 (.leaf 39892179600) (.leaf 40040320320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 38078211600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 36238041840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 41275911600 (.node 40893893040 (.node 40406137200 (.node 40273112880 (.leaf 40221381200) .empty) (.leaf 40447707300)) (.node 41204283120 (.leaf 41071258800) (.leaf 41256014800))) (.node 41570100000 (.node 41423382000 (.leaf 41320679400) (.leaf 41514673200)) (.node 41841399600 (.leaf 41585216400) (.leaf 41902660800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 43399184400 (.node 42601038480 (.node 42529410000 (.node 42368245920 (.leaf 42290648400) .empty) (.leaf 42549306800)) (.node 42911428560 (.leaf 42734062800) (.leaf 43221818640))) (.node 43751307600 (.node 43583940400 (.leaf 43532208720) (.leaf 43603837200)) (.node 44230586400 (.leaf 43913142000) (.leaf 88590502000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 42220105200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 89625135600 (.node 89077388400 (.node 88960014000 (.node 88926757920 (.leaf 88752163500) .empty) (.leaf 88990246800)) (.node 89257568400 (.leaf 89237148000) (.leaf 89392343040))) (.node 90123976800 (.node 89804206800 (.leaf 89791416000) (.leaf 89883794000)) (.node 90245915760 (.leaf 90207117000) (.leaf 90556305840))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 91487476080 (.node 91254683520 (.node 91080089100 (.node 90918427600 (.leaf 90789098400) .empty) (.leaf 91177086000)) (.node 91318172400 (.leaf 91287939600) (.leaf 91405314000))) (.node 91953061200 (.node 91585494000 (.leaf 91565073600) (.leaf 91720268640)) (.node 92211719600 (.leaf 92132132400) (.leaf 92363871600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 90683283600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 88729779600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 40201484400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 93582609120 (.node 93117024000 (.node 92884231440 (.node 92573841360 (.leaf 92535042600) .empty) (.leaf 93011209200)) (.node 93246353200 (.leaf 93206559600) (.leaf 93505011600))) (.node 94048194240 (.node 93646098000 (.leaf 93615865200) (.leaf 93892999200)) (.node 94410316000 (.leaf 94280986800) (.leaf 94460058000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 95534485200 (.node 95112388800 (.node 94862968200 (.node 94779828000 (.leaf 94691797200) .empty) (.leaf 94901766960)) (.node 95339134800 (.leaf 95212157040) (.leaf 95444949600))) (.node 95943790800 (.node 95832937200 (.leaf 95574278800) (.leaf 95910534720)) (.node 96220924800 (.leaf 95974023600) (.leaf 96363867600))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 94539645200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 97440314400 (.node 97019722800 (.node 96787983600 (.node 96738241600 (.leaf 96608912400) .empty) (.leaf 96919302480)) (.node 97190893800 (.leaf 97107753600) (.leaf 97229692560))) (.node 97862410800 (.node 97667060400 (.leaf 97540082640) (.leaf 97772875200)) (.node 98160862800 (.leaf 97902204400) (.leaf 98238460320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 99347648400 (.node 98936838000 (.node 98645847300 (.node 98548850400 (.leaf 98301949200) .empty) (.leaf 98691793200)) (.node 99115909200 (.leaf 99066167200) (.leaf 99247228080))) (.node 99768240000 (.node 99518819400 (.leaf 99435679200) (.leaf 99557618160)) (.node 100100800800 (.leaf 99868008240) (.leaf 100190336400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 98271716400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 96376119840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 101575153680 (.node 100629874800 (.node 100566385920 (.node 100488788400 (.leaf 100306206000) .empty) (.leaf 100599642000)) (.node 100973772900 (.leaf 100876776000) (.leaf 101264763600))) (.node 102195933840 (.node 101911409600 (.leaf 101846745000) (.leaf 102096165600)) (.node 102518262000 (.leaf 102428726400) (.leaf 102558055600))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 103903079280 (.node 103204701600 (.node 102927567600 (.node 102894311520 (.leaf 102816714000) .empty) (.leaf 102957800400)) (.node 103470166800 (.leaf 103301698500) (.leaf 103592689200))) (.node 104756652000 (.node 104239335200 (.leaf 104174670600) (.leaf 104424091200)) (.node 104885981200 (.leaf 104846187600) (.leaf 104962057200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 102634131600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 106231004880 (.node 105532627200 (.node 105255493200 (.node 105222237120 (.leaf 105144639600) .empty) (.leaf 105285726000)) (.node 105798092400 (.leaf 105629624100) (.leaf 105920614800))) (.node 107084577600 (.node 106567260800 (.leaf 106502596200) (.leaf 106752016800)) (.node 107213906800 (.leaf 107174113200) (.leaf 107289982800))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 109412503200 (.node 108248540400 (.node 107613651600 (.node 107583418800 (.leaf 107550162720) .empty) (.leaf 107957549700)) (.node 108830521800 (.leaf 108558930480) (.leaf 109079942400))) (.node 109878088320 (.node 109541832400 (.leaf 109502038800) (.leaf 109800490800)) (.node 110576466000 (.leaf 109941577200) (.leaf 111740428800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 107472565200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 104989444560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 100230130000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 92451902400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31925836800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 58 5 26771144400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 34918884000 =
      [0, 15131516400, 15131516400, 18623404800, 19787367600, 24443218800, 24443218800, 51214363200, 51214363200, 60526065600, 66345879600, 74493619200, 74493619200, 88461172800, 88461172800, 93117024000, 98936838000, 103592689200, 111740428800, 131527796400, 131527796400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 5 34918884000 = 26771144400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 58 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 58 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 58 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 58 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 58 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 58 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 58 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 58 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 58 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 58 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 58 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 58 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 58 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 58 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 58 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 58 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 58 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 58 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 58 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 58 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 58 5 20 phases = true := by
  decide +kernel

theorem exactSample_58_5 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((26771144400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 58 5 (by decide) 26771144400 34918884000 phases ?_ phasesBound witnessGap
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
