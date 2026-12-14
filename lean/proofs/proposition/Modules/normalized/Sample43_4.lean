import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 827706880 (.node 507911040 (.node 332560800 (.node 296281440 (.leaf 145495350) .empty) (.leaf 465585120)) (.node 775975200 (.leaf 698377680) (.leaf 814773960))) (.node 1396755360 (.node 1263731040 (.node 964426320 (.leaf 879438560) .empty) (.leaf 1338557220)) (.node 1519277760 (.leaf 1432569600) (.leaf 1596291840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2194901280 (.node 2007835830 (.node 1784742960 (.node 1758877120 (.leaf 1707145440) .empty) (.leaf 1834953120)) (.node 2136214080 (.leaf 2095133040) (.leaf 2158621920))) (.node 2677114440 (.node 2370251520 (.leaf 2327925600) (.leaf 2638315680)) (.node 2741779040 (.leaf 2690047360) (.leaf 2826766800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1683269280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3647083440 (.node 3458632320 (.node 3381618240 (.node 3294910080 (.leaf 3259095840) .empty) (.leaf 3414290880)) (.node 3569485920 (.leaf 3545609760) (.leaf 3621217600))) (.node 4020962400 (.node 3957473520 (.leaf 3870176310) (.leaf 3998554560)) (.node 4190266080 (.leaf 4057241760) (.leaf 4232592000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5407950240 (.node 5063238180 (.node 4552387840 (.node 4539454920 (.leaf 4500656160) .empty) (.leaf 4689107280)) (.node 5276631360 (.leaf 5121436320) (.leaf 5320972800))) (.node 5658649920 (.node 5483558080 (.leaf 5431826400) (.leaf 5509423920)) (.node 5860895040 (.leaf 5819814000) (.leaf 5883302880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4389802560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3200897700 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6983776800 (.node 6401795400 (.node 6252143040 (.node 6094932480 (.leaf 6052606560) .empty) (.leaf 6362996640)) (.node 6551447760 (.leaf 6414728320) (.leaf 6787740960))) (.node 7320032720 (.node 7270290720 (.node 7183313280 (.leaf 7138971840) .empty) (.leaf 7294166880)) (.node 7449361920 (.leaf 7371764400) (.leaf 7520990400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8225337120 (.node 7914947040 (.node 7745643360 (.node 7740352620 (.leaf 7723235520) .empty) (.leaf 7781922720)) (.node 8024496480 (.leaf 7957272960) (.leaf 8114483520))) (.node 8650081440 (.node 8277068800 (.leaf 8264135880) (.leaf 8413788240)) (.node 8933414490 (.leaf 8846117280) (.leaf 9001312320))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7682154480 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9602693100 (.node 9311702400 (.node 9182373200 (.node 9156507360 (.leaf 9132631200) .empty) (.leaf 9234104880)) (.node 9396354240 (.leaf 9383330880) (.leaf 9544494960))) (.node 9976824000 (.node 9777287520 (.leaf 9607983840) (.leaf 9886836960)) (.node 10126476360 (.leaf 10087677600) (.leaf 10139409280))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11245671360 (.node 11018847840 (.node 10907994240 (.node 10863652800 (.leaf 10795754970) .empty) (.leaf 10994971680)) (.node 11096445360 (.leaf 11044713680) (.leaf 11174042880))) (.node 11470324320 (.node 11406835440 (.leaf 11258694720) (.leaf 11465033580)) (.node 11639628000 (.leaf 11539859760) (.leaf 11749177440))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10708457760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9045653760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5919582240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12770334720 (.node 12105213120 (.node 12001749760 (.node 11988816840 (.leaf 11950018080) .empty) (.leaf 12056204160)) (.node 12658095450 (.leaf 12171725280) (.leaf 12725993280))) (.node 13269175920 (.node 13108011840 (.node 13036383360 (.leaf 12881188320) .empty) (.leaf 13121035200)) (.node 13332664800 (.leaf 13327374060) (.leaf 13358711520))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13967553600 (.node 13851157320 (.node 13701504960 (.node 13611517920 (.leaf 13501968480) .empty) (.leaf 13812358560)) (.node 13912778880 (.leaf 13864090240) (.leaf 13918544640))) (.node 14665931280 (.node 14520435930 (.leaf 14034065760) (.leaf 14632675200)) (.node 14898723840 (.leaf 14743528800) (.leaf 14970352320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13402200240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15635900280 (.node 15264540720 (.node 15195005280 (.node 15189714540 (.leaf 15131516400) .empty) (.leaf 15221052000)) (.node 15563845440 (.leaf 15364308960) (.leaf 15622967360))) (.node 15829894080 (.node 15713497800 (.leaf 15674699040) (.leaf 15775119360)) (.node 16382776410 (.leaf 15896406240) (.leaf 16411875480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17083392480 (.node 16845716160 (.node 16761064320 (.node 16605869280 (.leaf 16528271760) .empty) (.leaf 16832692800)) (.node 17052055020 (.leaf 16993856880) (.leaf 17057345760))) (.node 17498240760 (.node 17324667360 (.leaf 17126881200) (.leaf 17485307840)) (.node 17575838280 (.leaf 17537039520) (.leaf 17637459840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16495015680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14983375680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18695033280 (.node 18468209760 (.node 18390612240 (.node 18357356160 (.leaf 17758746720) .empty) (.leaf 18442343920)) (.node 18623404800 (.leaf 18496427040) (.leaf 18689916960))) (.node 18945732960 (.node 18856197360 (.leaf 18708056640) (.leaf 18914395500)) (.node 19187007840 (.leaf 18989221680) (.leaf 19347648320))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20304684400 (.node 19621087200 (.node 19499800320 (.node 19438178760 (.leaf 19399380000) .empty) (.leaf 19554575040)) (.node 20219696640 (.leaf 19801061280) (.leaf 20252952720))) (.node 20552257440 (.node 20358767520 (.leaf 20330550240) (.leaf 20485745280)) (.node 20718537840 (.leaf 20570397120) (.leaf 20776735980))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19360581240 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21483427680 (.node 21261720480 (.node 21209988800 (.node 21058773120 (.leaf 20851562160) .empty) (.leaf 21222921720)) (.node 21416915520 (.leaf 21300519240) (.leaf 21446014590))) (.node 22167024880 (.node 22082037120 (.leaf 21663401760) (.leaf 22115293200)) (.node 22221108000 (.leaf 22192890720) (.leaf 22348085760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23124060960 (.node 22713902640 (.node 22639076460 (.node 22593130560 (.leaf 22432737600) .empty) (.leaf 22670413920)) (.node 23072329280 (.leaf 22921113600) (.leaf 23085262200))) (.node 23434451040 (.node 23308355070 (.leaf 23279256000) (.leaf 23345768160)) (.node 23977633680 (.leaf 23525742240) (.leaf 24003499520))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22414597920 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 20808073440 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17692234560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11839164480 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 24934669760 (.node 24455471040 (.node 24276938400 (.node 24210426240 (.leaf 24083448480) .empty) (.leaf 24295078080)) (.node 24532754400 (.leaf 24501416940) (.leaf 24783454080))) (.node 25208108640 (.node 25141596480 (.node 24986401440 (.leaf 24947602680) .empty) (.leaf 25170695550)) (.node 25388082720 (.leaf 25296791520) (.leaf 25689343680))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 26421955560 (.node 26139278880 (.node 25945788960 (.node 25917571680 (.leaf 25865840000) .empty) (.leaf 26072766720)) (.node 26363757420 (.leaf 26157418560) (.leaf 26395094880))) (.node 26797010240 (.node 26645794560 (.leaf 26471839680) (.leaf 26745278560)) (.node 26848741920 (.leaf 26809943160) (.leaf 27003936960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25839974160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 27808129440 (.node 27596499840 (.node 27469522080 (.node 27159132000 (.leaf 27070449120) .empty) (.leaf 27551684160)) (.node 27728180480 (.leaf 27702314640) (.leaf 27779912160))) (.node 28226097900 (.node 27935107200 (.leaf 27861593760) (.leaf 28001619360)) (.node 28508135040 (.leaf 28334180160) (.leaf 28607619040))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 29414024640 (.node 28895376510 (.node 28758834720 (.node 28711082400 (.leaf 28672283640) .empty) (.leaf 28866277440)) (.node 29021472480 (.leaf 28932789600) (.leaf 29331862560))) (.node 29723934240 (.node 29564655120 (.leaf 29458840320) (.leaf 29670469920)) (.node 29863959840 (.leaf 29797447680) (.leaf 30088438380))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 28659350720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 27033036030 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 30795130080 (.node 30534624120 (.node 30469959520 (.node 30370475520 (.leaf 30196520640) .empty) (.leaf 30521691200)) (.node 30621175200 (.leaf 30573422880) (.leaf 30728617920))) (.node 31426995600 (.node 31276365120 (.node 31194203040 (.leaf 30883812960) .empty) (.leaf 31321180800)) (.node 62931588720 (.leaf 62881378560) (.leaf 63033062400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 63888624800 (.node 63474771360 (.node 63377774460 (.node 63319576320 (.leaf 63283762080) .empty) (.leaf 63452600640)) (.node 63785161440 (.leaf 63751905360) (.leaf 63836893120))) (.node 64017954000 (.node 63940356480 (.leaf 63901557720) (.leaf 63996791040)) (.node 64250746560 (.leaf 64208420640) (.leaf 64383770880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 63120039840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 65240114940 (.node 64895402880 (.node 64743719040 (.node 64740836160 (.leaf 64716331680) .empty) (.leaf 64793929200)) (.node 65146102560 (.leaf 64982380320) (.leaf 65181916800))) (.node 65647501920 (.node 65337111840 (.leaf 65314941120) (.leaf 65614245840)) (.node 65699233600 (.leaf 65686300680) (.leaf 65750965280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 66603176640 (.node 66246111360 (.node 66070761120 (.node 65880294480 (.leaf 65859131520) .empty) (.leaf 66113087040)) (.node 66462275880 (.leaf 66433176810) (.leaf 66578672160))) (.node 67008443040 (.node 66656269680 (.leaf 66606059520) (.leaf 66907320480)) (.node 67102455420 (.leaf 67044257280) (.leaf 67177281600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 65763898200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 64570836330 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 30107837760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 67933101600 (.node 67613305760 (.node 67548641160 (.node 67509842400 (.leaf 67259142720) .empty) (.leaf 67561574080)) (.node 67721472000 (.leaf 67626238680) (.leaf 67742634960))) (.node 68518610160 (.node 68441012640 (.node 68108451840 (.leaf 67975427520) .empty) (.leaf 68492744320)) (.node 68769660960 (.leaf 68740317360) (.leaf 68870783520))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 69488579160 (.node 69372182880 (.node 69061792800 (.node 69039622080 (.leaf 68964795900) .empty) (.leaf 69121483200)) (.node 69423914560 (.leaf 69410981640) (.leaf 69475646240))) (.node 69837768000 (.node 69604975440 (.leaf 69583812480) (.leaf 69795442080)) (.node 70009299360 (.leaf 69970792320) (.leaf 70148158080))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 68906597760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 70924133280 (.node 70733124000 (.node 70602657840 (.node 70380950640 (.leaf 70355084800) .empty) (.leaf 70632001440)) (.node 70827136380 (.leaf 70768938240) (.leaf 70901962560))) (.node 71286255040 (.node 71234523360 (.leaf 70983823680) (.leaf 71273322120)) (.node 71446152960 (.leaf 71350919640) (.leaf 71467315920))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 72464998320 (.node 72010498560 (.node 71833132800 (.node 71700108480 (.leaf 71657782560) .empty) (.leaf 71871639840)) (.node 72217425280 (.leaf 72165693600) (.leaf 72243291120))) (.node 72764303040 (.node 72595464480 (.leaf 72494341920) (.leaf 72689476860)) (.node 72795602880 (.leaf 72786473760) (.leaf 72846164160))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 71496414990 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 70303353120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 74028034080 (.node 73358755470 (.node 73308493440 (.node 73148595520 (.leaf 73135662600) .empty) (.leaf 73329656400)) (.node 73695473280 (.leaf 73562448960) (.leaf 73872839040))) (.node 74551817340 (.node 74105631600 (.leaf 74053899920) (.leaf 74327338800)) (.node 74708504640 (.leaf 74657943360) (.leaf 74959204320))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 75890374560 (.node 75277762560 (.node 75191996880 (.node 75170833920 (.leaf 75010936000) .empty) (.leaf 75221095950)) (.node 75557813760 (.leaf 75424789440) (.leaf 75735179520))) (.node 76414157820 (.node 75967972080 (.leaf 75916240400) (.leaf 76189679280)) (.node 76520283840 (.leaf 76472355960) (.leaf 76570845120))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 74998003080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 77752715040 (.node 77083436430 (.node 77033174400 (.node 76873276480 (.leaf 76860343560) .empty) (.leaf 77054337360)) (.node 77420154240 (.leaf 77140103040) (.leaf 77597520000))) (.node 78276498300 (.node 77830312560 (.leaf 77778580880) (.leaf 78052019760)) (.node 78433185600 (.leaf 78382624320) (.leaf 78683885280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 80138838780 (.node 79282494720 (.node 78916677840 (.node 78895514880 (.leaf 78735616960) .empty) (.leaf 78945776910)) (.node 79615055520 (.leaf 79459860480) (.leaf 79914360240))) (.node 80597957440 (.node 80546225760 (.leaf 80295526080) (.leaf 80585024520)) (.node 80779018320 (.leaf 80757855360) (.leaf 81477396000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 78722684040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 76821544800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73096863840 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 67199452320 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24055231200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 43 4 20540520000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 25689343680 =
      [0, 5148823680, 5751345600, 9174765600, 12543410880, 14652237600, 14652237600, 35192757600, 36699062400, 44997432480, 48475627200, 50392742400, 51296525280, 58143365280, 58444626240, 73480286880, 74849654880, 76657220640, 82545503040, 93774320640, 94979364480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 4 25689343680 = 20540520000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 43 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 43 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 43 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 43 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 43 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 43 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 43 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 43 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 43 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 43 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 43 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 43 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 43 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 43 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 43 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 43 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 43 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 43 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 43 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 43 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 43 4 20 phases = true := by
  decide +kernel

theorem exactSample_43_4 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((20540520000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 43 4 (by decide) 20540520000 25689343680 phases ?_ phasesBound witnessGap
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
