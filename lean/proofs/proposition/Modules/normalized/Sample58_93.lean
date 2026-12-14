import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 820900080 (.node 543182640 (.node 190466640 (.node 181060880 (.leaf 159279120) .empty) (.leaf 362121760)) (.node 698377680 (.leaf 590934960) (.leaf 798145920))) (.node 1396755360 (.node 1008767760 (.node 997682400 (.leaf 867681360) .empty) (.leaf 1197218880)) (.node 1862340480 (.leaf 1656935280) (.leaf 1888206320))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3159327600 (.node 2715913200 (.node 2405523120 (.node 2345832720 (.leaf 2250328080) .empty) (.leaf 2423781360)) (.node 2909907000 (.leaf 2760254640) (.leaf 3103900800))) (.node 3776412640 (.node 3595351760 (.leaf 3558400560) (.leaf 3608284680)) (.node 4100730480 (.leaf 3957473520) (.leaf 4112668560))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2069267200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5302497200 (.node 4811046240 (.node 4655851200 (.node 4634688240 (.leaf 4423058640) .empty) (.leaf 4714049340)) (.node 5121436320 (.leaf 4888643760) (.leaf 5244679440))) (.node 5720045760 (.node 5520509280 (.leaf 5311902960) (.leaf 5664618960)) (.node 5855628240 (.leaf 5819814000) (.leaf 5919582240))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7009642640 (.node 6666332400 (.node 6130204080 (.node 6119118720 (.leaf 6011525520) .empty) (.leaf 6518191680)) (.node 6925578660 (.leaf 6828581760) (.leaf 6983776800))) (.node 7449361920 (.node 7343547120 (.leaf 7265578320) (.leaf 7371764400)) (.node 7526959440 (.leaf 7467269040) (.leaf 7610526000))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5989117680 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4190266080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8716788080 (.node 8280763920 (.node 7927199280 (.node 7881690960 (.leaf 7863215360) .empty) (.leaf 8031343320)) (.node 8535727200 (.leaf 8302934640) (.leaf 8679836880))) (.node 9234104880 (.node 9078909840 (.leaf 8729721000) (.leaf 9222166800)) (.node 9544494960 (.leaf 9365423760) (.leaf 9570360800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10641945600 (.node 10423933520 (.node 10242872640 (.node 10010080080 (.leaf 9777287520) .empty) (.leaf 10366115760)) (.node 10442409120 (.leaf 10433339280) (.leaf 10475665200))) (.node 11110554000 (.node 10941250320 (.leaf 10841482080) (.leaf 10977064560)) (.node 11717225520 (.leaf 11277506240) (.leaf 11787768720))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9599269680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12731962320 (.node 12464983440 (.node 12131078960 (.node 12105213120 (.leaf 12047014980) .empty) (.leaf 12454401960)) (.node 12604054320 (.leaf 12570798240) (.leaf 12648395760))) (.node 13152779640 (.node 13036383360 (.leaf 13003127280) (.leaf 13142198160)) (.node 13402200240 (.leaf 13187013840) (.leaf 13424370960))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15131516400 (.node 14486860080 (.node 14258544300 (.node 13953859920 (.leaf 13838224400) .empty) (.leaf 14371877520)) (.node 14898723840 (.leaf 14665931280) (.leaf 15033498480))) (.node 15545369840 (.node 15183248080 (.leaf 15164772480) (.leaf 15364308960)) (.node 15597101520 (.leaf 15563845440) (.leaf 15763381920))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13657163520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11950018080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7837349520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17326417680 (.node 16909205040 (.node 16838661840 (.node 16470073620 (.leaf 16241757840) .empty) (.leaf 16890393520)) (.node 17252515280 (.leaf 17071454400) (.leaf 17304246960))) (.node 17725490640 (.node 17586419760 (.node 17575838280 (.leaf 17541604080) .empty) (.leaf 17692234560)) (.node 17996655600 (.leaf 17853398640) (.leaf 18124563600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19011392400 (.node 18597538960 (.node 18308450160 (.node 18274215960 (.leaf 18263634480) .empty) (.leaf 18523636560)) (.node 18940849200 (.leaf 18778599840) (.leaf 18959660720))) (.node 19751553360 (.node 19608296400 (.leaf 19321782480) (.leaf 19618063920)) (.node 20086672320 (.leaf 19787367600) (.leaf 20252952720))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18157819680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21494513040 (.node 21129348240 (.node 20718537840 (.node 20485745280 (.leaf 20304684400) .empty) (.leaf 20951330400)) (.node 21363194160 (.leaf 21184122960) (.leaf 21478176720))) (.node 22048781040 (.node 21896194320 (.leaf 21591509940) (.leaf 22011829840)) (.node 22192890720 (.leaf 22139797680) (.leaf 22425683280))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23385070800 (.node 23118091920 (.node 22846926960 (.node 22707856080 (.leaf 22697274600) .empty) (.leaf 22865402560)) (.node 23245999920 (.leaf 23201658480) (.leaf 23279256000))) (.node 23900036160 (.node 23744841120 (.leaf 23718975280) (.leaf 23803039260)) (.node 24132828720 (.leaf 24062285520) (.leaf 24210426240))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22447854000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20286208800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25407645120 (.node 25008572160 (.node 24872989680 (.node 24809035680 (.leaf 24739500240) .empty) (.leaf 24908803920)) (.node 25208108640 (.leaf 25063998960) (.leaf 25374389040))) (.node 25607181600 (.node 25426120720 (.leaf 25416714960) (.leaf 25483938480)) (.node 26072766720 (.leaf 25839974160) (.leaf 26250784560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27314327040 (.node 26771144400 (.node 26615949360 (.node 26538351840 (.leaf 26305559280) .empty) (.leaf 26627887440)) (.node 27133266160 (.leaf 27120333240) (.leaf 27170217360))) (.node 27968363280 (.node 27624717120 (.leaf 27569290320) (.leaf 27818710920)) (.node 28239528240 (.leaf 28012704720) (.leaf 28323094800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26279693440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29183721840 (.node 28866277440 (.node 28584475920 (.node 28478289840 (.leaf 28400692320) .empty) (.leaf 28840411600)) (.node 29021472480 (.leaf 28924475580) (.leaf 29071682640))) (.node 29730935520 (.node 29331862560 (.leaf 29246096880) (.leaf 29719850160)) (.node 29860936560 (.leaf 29838528720) (.leaf 29930472000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30961410480 (.node 30366496160 (.node 30137682960 (.node 30130008480 (.leaf 30030240240) .empty) (.leaf 30185435280)) (.node 30547557040 (.leaf 30538151280) (.leaf 30728617920))) (.node 31215366000 (.node 31136004900 (.leaf 31039008000) (.leaf 31194203040)) (.node 31659788160 (.leaf 31426995600) (.leaf 31737385680))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29994426000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28382785200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24572548000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16062686640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 32940147240 (.node 32291653680 (.node 32241769560 (.node 32073641600 (.leaf 31892580720) .empty) (.leaf 32254702480)) (.node 32746153440 (.leaf 32690726640) (.leaf 32823750960))) (.node 33504221520 (.node 33426272880 (.node 33347534220 (.leaf 33134141040) .empty) (.leaf 33444531120)) (.node 33780787040 (.leaf 33599726160) (.leaf 33961847920))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35259119280 (.node 34852371840 (.node 34652835360 (.node 34453298880 (.leaf 34193118960) .empty) (.leaf 34841286480)) (.node 35051908320 (.leaf 34982372880) (.leaf 35151676560))) (.node 36160444320 (.node 35659587600 (.leaf 35306871600) (.leaf 35690775120)) (.node 36352396080 (.leaf 36336802320) (.leaf 36548431920))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 33987713760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37780863120 (.node 37363205880 (.node 37014017040 (.node 36781224480 (.leaf 36664828200) .empty) (.leaf 37246809600)) (.node 37479602160 (.leaf 37413090000) (.leaf 37691231760))) (.node 38625657840 (.node 37867589760 (.leaf 37812162960) (.leaf 38468970540)) (.node 38768914800 (.leaf 38721162480) (.leaf 38876357520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 79914360240 (.node 79556857380 (.node 79382262960 (.node 39574735200 (.leaf 39375198720) .empty) (.leaf 79459860480)) (.node 79636218480 (.leaf 79615055520) (.leaf 79847848080))) (.node 80170176240 (.node 80080640640 (.leaf 79964244360) (.leaf 80158238160)) (.node 80546225760 (.leaf 80313433200) (.leaf 80662622040))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 39109150080 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 36614944080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 82020578640 (.node 81167005920 (.node 81080279280 (.node 80990647920 (.leaf 80779018320) .empty) (.leaf 81111579120)) (.node 81847125360 (.leaf 81768386700) (.leaf 81925074000))) (.node 82674614880 (.node 82175773680 (.leaf 82068330960) (.leaf 82408566240)) (.node 83073687840 (.leaf 82874151360) (.leaf 83273224320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 85035796560 (.node 84581296800 (.node 83979916020 (.node 83727724080 (.leaf 83679971760) .empty) (.leaf 84080440080)) (.node 84757654800 (.leaf 84668023440) (.leaf 84969284400))) (.node 85667662080 (.node 85202076960 (.leaf 85085680680) (.leaf 85434869520)) (.node 85833942480 (.leaf 85784058360) (.leaf 85900454640))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 83572529040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 87796051200 (.node 87142014960 (.node 86789298960 (.node 86288442240 (.leaf 86112084240) .empty) (.leaf 86831624880)) (.node 87297210000 (.leaf 87189767280) (.leaf 87596514720))) (.node 88944665040 (.node 88461172800 (.leaf 87995587680) (.leaf 88849160400)) (.node 89022613680 (.leaf 89004355440) (.leaf 89101352340))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 90699562800 (.node 90194184080 (.node 89789459760 (.node 89758159920 (.leaf 89702733120) .empty) (.leaf 90157232880)) (.node 90375244960 (.leaf 90207117000) (.leaf 90556305840))) (.node 91233520560 (.node 90789098400 (.leaf 90711500880) (.leaf 91021890960)) (.node 91312881660 (.leaf 91254683520) (.leaf 91409878560))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 89314745520 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 86096490480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 80712506160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 92454460560 (.node 92263451280 (.node 91910735280 (.node 91901329520 (.leaf 91720268640) .empty) (.leaf 92082390400)) (.node 92318878080 (.leaf 92311203600) (.leaf 92418646320))) (.node 92717951040 (.node 92587950000 (.node 92541168720 (.leaf 92518414560) .empty) (.leaf 92610357840)) (.node 92917487520 (.leaf 92729036400) (.leaf 93117024000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 94125791760 (.node 93789535840 (.node 93582609120 (.node 93377203920 (.leaf 93265164720) .empty) (.leaf 93608474960)) (.node 94048194240 (.leaf 93970596720) (.leaf 94066101360))) (.node 94824169440 (.node 94480523280 (.leaf 94436181840) (.leaf 94630175640)) (.node 95134559520 (.leaf 94879596240) (.leaf 95278669200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 93202789680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 96434317980 (.node 95910534720 (.node 95820999120 (.node 95677742160 (.leaf 95328553320) .empty) (.leaf 95832937200)) (.node 96354956880 (.leaf 96143327280) (.leaf 96376119840))) (.node 96964948080 (.node 96608912400 (.leaf 96531314880) (.leaf 96841704960)) (.node 97032171600 (.leaf 97022765840) (.leaf 97240777920))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 98238460320 (.node 97709386320 (.node 97575896880 (.node 97540082640 (.leaf 97440314400) .empty) (.leaf 97639850880)) (.node 97850472720 (.leaf 97731794160) (.leaf 97876338560))) (.node 98645847300 (.node 98386601040 (.leaf 98316057840) (.leaf 98548850400)) (.node 98729911280 (.leaf 98704045440) (.leaf 99063815760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 97384887600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 95315620400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 100001032560 (.node 99583484000 (.node 99247228080 (.node 99202886640 (.leaf 99169630560) .empty) (.leaf 99330794640)) (.node 99647467920 (.leaf 99601959600) (.leaf 99751611960))) (.node 100333593360 (.node 100255995840 (.leaf 100023203280) (.leaf 100309088880)) (.node 100437056720 (.leaf 100400105520) (.leaf 100449989640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 101497556160 (.node 101085692400 (.node 100942435440 (.node 100857376620 (.leaf 100799178480) .empty) (.leaf 100954373520)) (.node 101290629440 (.leaf 101264763600) (.leaf 101319538320))) (.node 102162677760 (.node 101963141280 (.leaf 101730348720) (.leaf 102144202160)) (.node 102362214240 (.leaf 102195933840) (.leaf 102561750720))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 100552692240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 104185252080 (.node 103508037360 (.node 102840590160 (.node 102830822640 (.leaf 102697333200) .empty) (.leaf 103437494160)) (.node 103851347600 (.leaf 103670286720) (.leaf 104174670600))) (.node 104723395920 (.node 104324322960 (.leaf 104291066880) (.leaf 104452230960)) (.node 104862466800 (.leaf 104756652000) (.leaf 104873048280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 106207128720 (.node 105539681520 (.node 105196371280 (.node 105144639600 (.leaf 105122468880) .empty) (.leaf 105377432160)) (.node 105674128560 (.leaf 105558493040) (.leaf 105978812940))) (.node 106851785040 (.node 106618992480 (.leaf 106386199920) (.leaf 106753767120)) (.node 106903516720 (.leaf 106885041120) (.leaf 107084577600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 104907282480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 102661518960 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 99092033040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 91487476080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31749323760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 58 93 31659788160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (93 * (maximumGapScale / 10) : ℕ) 82408566240 =
      [0, 3724680960, 8380532160, 18623404800, 25141596480, 30961410480, 38410772400, 70070560560, 70070560560, 76355959680, 79149470400, 88461172800, 98005667760, 103592689200, 115465109760, 116396280000, 117560242800, 119422583280, 126871945200, 130596626160, 134088514560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 93 82408566240 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 58 93 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 58 93 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 58 93 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 58 93 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 58 93 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 58 93 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 58 93 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 58 93 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 58 93 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 58 93 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 58 93 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 58 93 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 58 93 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 58 93 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 58 93 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 58 93 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 58 93 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 58 93 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 58 93 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 58 93 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 58 93 20 phases = true := by
  decide +kernel

theorem exactSample_58_93 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((93 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 58 93 (by decide) 31659788160 82408566240 phases ?_ phasesBound witnessGap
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
