import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 552882330 (.node 155195040 (.node 109549440 (.leaf 42325920) .empty) (.leaf 465585120)) (.node 761866560 (.leaf 665121600) (.leaf 787913280))) (.node 1338557220 (.node 1241560320 (.node 1222160940 (.leaf 1189828640) .empty) (.leaf 1293292000)) (.node 1481407200 (.leaf 1468383840) (.leaf 1729316160))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2228157360 (.node 2095133040 (.node 2061876960 (.leaf 1895596560) .empty) (.leaf 2148854400)) (.node 2327925600 (.leaf 2278916640) (.leaf 2394437760))) (.node 2677114440 (.node 2638315680 (.leaf 2599516920) (.leaf 2664181520)) (.node 2835836640 (.leaf 2715913200) (.leaf 2903060160))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4015671660 (.node 3555377280 (.node 3346393050 (.node 3259095840 (.leaf 3204321120) .empty) (.leaf 3458632320)) (.node 3724680960 (.leaf 3581424000) (.leaf 3983339360))) (.node 4274917920 (.node 4086802720 (.leaf 4035071040) (.leaf 4261894560)) (.node 4655851200 (.leaf 4522826880) (.leaf 4855387680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5431826400 (.node 5121436320 (.node 5021668080 (.node 4994458560 (.leaf 4942365120) .empty) (.leaf 5072427360)) (.node 5354228880 (.leaf 5187948480) (.leaf 5393027640))) (.node 5742216480 (.node 5509423920 (.leaf 5470625160) (.leaf 5696570880)) (.node 6052606560 (.leaf 5997831840) (.leaf 6139903770))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4888643760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2948705760 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7055405280 (.node 6776850080 (.node 6518191680 (.node 6374934720 (.leaf 6348888000) .empty) (.leaf 6584703840)) (.node 6828581760 (.leaf 6809182380) (.leaf 6880313440))) (.node 7648898400 (.node 7449361920 (.node 7100173080 (.leaf 7068428640) .empty) (.leaf 7547379840)) (.node 7787969280 (.leaf 7682154480) (.leaf 7815178800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8791342560 (.node 8225337120 (.node 8186538360 (.node 8147739600 (.leaf 7981459200) .empty) (.leaf 8199471280)) (.node 8302934640 (.leaf 8264135880) (.leaf 8487974880))) (.node 9142398720 (.node 9045653760 (.leaf 8933414490) (.leaf 9092603520)) (.node 9311702400 (.leaf 9168445440) (.leaf 9378214560))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7914947040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10442409120 (.node 9861939360 (.node 9673824160 (.node 9622092480 (.leaf 9602693100) .empty) (.leaf 9848916000)) (.node 10271971710 (.leaf 10242872640) (.leaf 10340890560))) (.node 10708457760 (.node 10581480000 (.leaf 10475665200) (.leaf 10608689520)) (.node 10941250320 (.leaf 10774969920) (.leaf 10980049080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11935909440 (.node 11281485600 (.node 11107530720 (.node 11057646600 (.leaf 11018847840) .empty) (.leaf 11174042880)) (.node 11794823040 (.leaf 11584853280) (.leaf 11886114240))) (.node 12312139840 (.node 12105213120 (.leaf 11961956160) (.leaf 12171725280)) (.node 12396203820 (.leaf 12363871520) (.leaf 12415603200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10992982000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9570360800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6252143040 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13501968480 (.node 13235919840 (.node 13036383360 (.node 12815843040 (.leaf 12655450080) .empty) (.leaf 13065482430)) (.node 13374990720 (.leaf 13269175920) (.leaf 13402200240))) (.node 13786492720 (.node 13760626880 (.node 13734761040 (.leaf 13568480640) .empty) (.leaf 13773559800)) (.node 13851157320 (.leaf 13812358560) (.leaf 13901041440))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15053918880 (.node 14755466880 (.node 14588333760 (.node 14094531360 (.leaf 14074996320) .empty) (.leaf 14679624960)) (.node 14965236000 (.leaf 14898723840) (.leaf 14980885920))) (.node 15209113920 (.node 15157382240 (.leaf 15105650560) (.leaf 15189714540)) (.node 15609353760 (.leaf 15448960800) (.leaf 15858993150))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13967553600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16567070520 (.node 16295479200 (.node 16188036480 (.node 16168501440 (.leaf 16062686640) .empty) (.leaf 16195710960)) (.node 16528271760 (.leaf 16361991360) (.leaf 16554137600))) (.node 16761064320 (.node 16644668040 (.leaf 16605869280) (.leaf 16694552160)) (.node 16888042080 (.leaf 16868507040) (.leaf 17110253160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17950892960 (.node 17774396640 (.node 17692234560 (.node 17548977600 (.leaf 17473135680) .empty) (.leaf 17758746720)) (.node 17866828980 (.leaf 17847429600) (.leaf 17899161280))) (.node 18157819680 (.node 18002624640 (.leaf 17983225260) (.leaf 18084306240)) (.node 18468209760 (.leaf 18242471520) (.leaf 18652503870))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17381844480 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16029430560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 19360581240 (.node 19244184960 (.node 19088989920 (.node 18981547200 (.leaf 18962012160) .empty) (.leaf 19155502080)) (.node 19321782480 (.leaf 19282983720) (.leaf 19347648320))) (.node 19554575040 (.node 19438178760 (.leaf 19399380000) (.leaf 19488062880)) (.node 19681552800 (.leaf 19662017760) (.leaf 20175355200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20796135360 (.node 20660339700 (.node 20567907360 (.node 20552257440 (.leaf 20485745280) .empty) (.leaf 20640940320)) (.node 20744403680 (.leaf 20692672000) (.leaf 20776735980))) (.node 20951330400 (.node 20877816960 (.leaf 20869168320) (.leaf 20884818240)) (.node 21261720480 (.leaf 21035982240) (.leaf 21446014590))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 20342488320 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 44359915600 (.node 22076494440 (.node 21949012800 (.node 21882500640 (.leaf 21775057920) .empty) (.leaf 22037695680)) (.node 44308183920 (.leaf 22115293200) (.leaf 44346982680))) (.node 44463378960 (.node 44422297920 (.leaf 44385781440) (.leaf 44426622240)) (.node 44696171520 (.leaf 44629659360) (.leaf 44795939760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 45679073440 (.node 45294780960 (.node 45128500560 (.node 44962220160 (.leaf 44928964080) .empty) (.leaf 45161756640)) (.node 45555713280 (.leaf 45542689920) (.leaf 45627341760))) (.node 45801936180 (.node 45730805120 (.leaf 45685539900) (.leaf 45782536800)) (.node 46262230560 (.leaf 46092926880) (.leaf 46358975520))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 44875242720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 21755522880 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18822941280 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12642426720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 47140493400 (.node 46988282880 (.node 46914547680 (.node 46868902080 (.leaf 46558512000) .empty) (.leaf 46981771200)) (.node 47101694640 (.leaf 47024097120) (.leaf 47127560480))) (.node 47256889680 (.node 47215808640 (.node 47179292160 (.leaf 47153426320) .empty) (.leaf 47220132960)) (.node 47489682240 (.leaf 47423170080) (.leaf 47668753440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 48420852480 (.node 48088291680 (.node 47922011280 (.node 47809772010 (.leaf 47755730880) .empty) (.leaf 47955267360)) (.node 48336200640 (.leaf 48188059920) (.leaf 48349224000))) (.node 48576047520 (.node 48479050620 (.leaf 48472584160) (.leaf 48524315840)) (.node 49055741280 (.leaf 48595446900) (.leaf 49152486240))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 47722474800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 49934004120 (.node 49781793600 (.node 49695085440 (.node 49662412800 (.leaf 49485047040) .empty) (.leaf 49775281920)) (.node 49895205360 (.leaf 49817607840) (.leaf 49921071200))) (.node 50310580320 (.node 50009319360 (.leaf 49972802880) (.leaf 50283192960)) (.node 50494822560 (.leaf 50462264160) (.leaf 50515985520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 51272561340 (.node 50981570640 (.node 50748778080 (.node 50715522000 (.leaf 50603282730) .empty) (.leaf 50881802400)) (.node 51214363200 (.leaf 51142734720) (.leaf 51266094880))) (.node 51835143360 (.node 51369558240 (.leaf 51317826560) (.leaf 51388957620)) (.node 51945996960 (.leaf 51849252000) (.leaf 52145533440))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 50549241600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 49352022720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 52727514840 (.node 52611118560 (.node 52568792640 (.node 52488596160 (.leaf 52455923520) .empty) (.leaf 52575304320)) (.node 52688716080 (.leaf 52649917320) (.leaf 52714581920))) (.node 53255774880 (.node 53076703680 (.node 52802830080 (.leaf 52766313600) .empty) (.leaf 53104091040)) (.node 53309496240 (.leaf 53288333280) (.leaf 53342752320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 54163068960 (.node 54007873920 (.node 53675313120 (.node 53542288800 (.leaf 53509032720) .empty) (.leaf 53775081360)) (.node 54066072060 (.leaf 54059605600) (.leaf 54111337280))) (.node 54939044160 (.node 54642762720 (.leaf 54628654080) (.leaf 54688344480)) (.node 55072068480 (.leaf 54963548640) (.leaf 55362303360))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 53396793450 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 56103006960 (.node 55559824320 (.node 55482226800 (.node 55443428040 (.leaf 55404629280) .empty) (.leaf 55521025560)) (.node 56049285600 (.leaf 55897601760) (.leaf 56081844000))) (.node 56302543440 (.node 56190304170 (.leaf 56136263040) (.leaf 56198862720)) (.node 56468823840 (.leaf 56335799520) (.leaf 56568592080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 57481855200 (.node 56956579680 (.node 56859582780 (.node 56853116320 (.leaf 56801384640) .empty) (.leaf 56904848000)) (.node 57422164800 (.leaf 57150573480) (.leaf 57436273440))) (.node 58155814080 (.node 57757059360 (.leaf 57732554880) (.leaf 57865579200)) (.node 58198140000 (.leaf 58162325760) (.leaf 58236938760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 56635104240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 55368815040 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 52278557760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 58983814890 (.node 58691112480 (.node 58353335040 (.node 58314536280 (.leaf 58275737520) .empty) (.leaf 58508530080)) (.node 58875354720 (.leaf 58842796320) (.leaf 58929773760))) (.node 59362102800 (.node 59129310240 (.node 59096054160 (.leaf 58992373440) .empty) (.leaf 59262334560)) (.node 59594895360 (.leaf 59428614960) (.leaf 59646627040))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 60949324800 (.node 60275365920 (.node 60215675520 (.node 59750090400 (.leaf 59698358720) .empty) (.leaf 60232011840)) (.node 60526065600 (.leaf 60322372110) (.leaf 60659089920))) (.node 61043382400 (.node 60991650720 (.leaf 60955836480) (.leaf 61030449480)) (.node 61108047000 (.leaf 61069248240) (.leaf 61302040800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 59653093500 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 62440137760 (.node 62087145120 (.node 61922820960 (.node 61785884160 (.leaf 61723284480) .empty) (.leaf 62055845280)) (.node 62222125680 (.leaf 62155613520) (.leaf 62388406080))) (.node 63009186240 (.node 62491869440 (.leaf 62446604220) (.leaf 62543601120)) (.node 63068876640 (.leaf 63025522560) (.leaf 63115882830))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 63901557720 (.node 63811027280 (.node 63749347200 (.node 63742835520 (.leaf 63452600640) .empty) (.leaf 63785161440)) (.node 63836893120 (.leaf 63823960200) (.leaf 63862758960))) (.node 64716331680 (.node 64462376160 (.leaf 64095551520) (.leaf 64579394880)) (.node 64880655840 (.leaf 64849356000) (.leaf 64949124240))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63319576320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 61668865440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 66113087040 (.node 65500475040 (.node 65240114940 (.node 65233648480 (.leaf 65181916800) .empty) (.leaf 65285380160)) (.node 65862387360 (.leaf 65802696960) (.leaf 65909393550))) (.node 66578672160 (.node 66536346240 (.leaf 66246111360) (.leaf 66542857920)) (.node 66617470920 (.leaf 66604538000) (.leaf 66656269680))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 67917229380 (.node 67642866720 (.node 67255886880 (.node 67160653560 (.leaf 66889062240) .empty) (.leaf 67509842400)) (.node 67742634960 (.leaf 67674166560) (.leaf 67809147120))) (.node 68033625660 (.node 67975427520 (.leaf 67923695840) (.leaf 68027159200)) (.node 68293985760 (.leaf 68208220080) (.leaf 68307988320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 66695068440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 69488579160 (.node 69372182880 (.node 69294585360 (.node 68702904270 (.leaf 68694968160) .empty) (.leaf 69333384120)) (.node 69410981640 (.leaf 69398048720) (.leaf 69449780400))) (.node 70303353120 (.node 70049397600 (.leaf 69682572960) (.leaf 70088467680)) (.node 70467677280 (.leaf 70436377440) (.leaf 70536145680))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 71234523360 (.node 70827136380 (.node 70768938240 (.node 70717206560 (.leaf 70710740100) .empty) (.leaf 70820669920)) (.node 71001730800 (.leaf 70935218640) (.leaf 71101499040))) (.node 71855303520 (.node 71488478880 (.leaf 71449408800) (.leaf 71496414990)) (.node 72126894840 (.leaf 72088096080) (.leaf 72165693600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 70602657840 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 68655898080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 65015636400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 58249871680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 46471214790 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 43 6 22037695680) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 13773559800 =
      [0, 232792560, 620780160, 22658475840, 22658475840, 22891268400, 33910116240, 33987713760, 34880085240, 35345670360, 46209323160, 62892789960, 63203180040, 66733867200, 66966659760, 67277049840, 79731451800, 79886646840, 84930485640, 85396070760, 96414918600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 6 13773559800 = 22037695680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 43 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 43 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 43 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 43 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 43 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 43 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 43 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 43 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 43 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 43 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 43 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 43 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 43 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 43 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 43 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 43 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 43 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 43 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 43 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 43 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 43 6 20 phases = true := by
  decide +kernel

theorem exactSample_43_6 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((22037695680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 43 6 (by decide) 22037695680 13773559800 phases ?_ phasesBound witnessGap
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
