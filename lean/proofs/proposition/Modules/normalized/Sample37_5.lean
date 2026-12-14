import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 479278800 (.node 232792560 (.node 166280400 (.leaf 89535600) .empty) (.leaf 387987600)) (.node 529074000 (.leaf 498841200) (.leaf 551350800))) (.node 853572720 (.node 775975200 (.node 698377680 (.leaf 646646000) .empty) (.leaf 831402000)) (.node 931170240 (.leaf 890089200) (.leaf 1163962800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2036934900 (.node 1701176400 (.node 1454953500 (.node 1375592400 (.leaf 1330243200) .empty) (.leaf 1681279600)) (.node 1862340480 (.leaf 1829084400) (.leaf 1939938000))) (.node 2198596400 (.node 2095133040 (.leaf 2059318800) (.leaf 2161645200)) (.node 2417461200 (.leaf 2222110800) (.leaf 2494206000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1309458150 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3159327600 (.node 2909907000 (.node 2826766800 (.node 2756754000 (.leaf 2715913200) .empty) (.leaf 2856999600)) (.node 3026303280 (.leaf 2974571600) (.leaf 3103900800))) (.node 3297894600 (.node 3218014800 (.leaf 3181498320) (.leaf 3259095840)) (.node 3628825200 (.leaf 3491888400) (.leaf 3637383750))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4423058640 (.node 4190266080 (.node 4029102000 (.node 4009205200 (.leaf 3703518000) .empty) (.leaf 4157010000)) (.node 4364860500 (.leaf 4267863600) (.leaf 4387244400))) (.node 4822131600 (.node 4550036400 (.leaf 4526522000) (.leaf 4745386800)) (.node 5043838800 (.leaf 4888643760) (.leaf 5084679600))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3658168800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2560718160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5625820200 (.node 5487253200 (.node 5396554800 (.node 5354228880 (.leaf 5237832600) .empty) (.leaf 5431826400)) (.node 5545940400 (.leaf 5509423920) (.leaf 5587021440))) (.node 6031443600 (.node 5965309350 (.node 5956750800 (.leaf 5819814000) .empty) (.leaf 5986094400)) (.node 6357027600 (.leaf 6337130800) (.leaf 6518191680))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7216569360 (.node 6854447600 (.node 6715170000 (.node 6692786100 (.leaf 6651216000) .empty) (.leaf 6750984240)) (.node 6877962000 (.leaf 6867380520) (.leaf 7150057200))) (.node 7565758200 (.node 7371764400 (.leaf 7290082800) (.leaf 7482618000)) (.node 7724480400 (.leaf 7682154480) (.leaf 7759752000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6595789200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8665056400 (.node 8293234950 (.node 8147739600 (.node 7953745800 (.leaf 7889081200) .empty) (.leaf 8284676400)) (.node 8326810800 (.leaf 8314020000) (.leaf 8359369200))) (.node 8923714800 (.node 8695486800 (.leaf 8684953200) (.leaf 8846117280)) (.node 9020711700 (.leaf 8979141600) (.leaf 9043095600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10010080080 (.node 9618008400 (.node 9477982800 (.node 9205887600 (.leaf 9182373200) .empty) (.leaf 9544494960)) (.node 9810543600 (.leaf 9748188450) (.leaf 9893683800))) (.node 10217006800 (.node 10087677600 (.leaf 10052406000) (.leaf 10143104400)) (.node 10475665200 (.leaf 10281671400) (.leaf 10612602000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9078909840 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7815178800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5154692400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11307067200 (.node 11023412400 (.node 10941250320 (.node 10808226000 (.leaf 10687294800) .empty) (.leaf 11012878800)) (.node 11174042880 (.leaf 11096445360) (.leaf 11251640400))) (.node 11533813200 (.node 11406835440 (.node 11371021200 (.leaf 11348637300) .empty) (.leaf 11510298800)) (.node 11805908400 (.leaf 11768957200) (.leaf 11823411600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12609597000 (.node 12380331600 (.node 12221609400 (.node 12138469200 (.leaf 12076114050) .empty) (.leaf 12338005680)) (.node 12471030000 (.leaf 12415603200) (.leaf 12544932400))) (.node 13136151600 (.node 12803590800 (.leaf 12674261600) (.leaf 12982662000)) (.node 13269175920 (.leaf 13226850000) (.leaf 13340804400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11872420560 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14096882800 (.node 13676562900 (.node 13579566000 (.node 13501968480 (.leaf 13424370960) .empty) (.leaf 13634992800)) (.node 13838224400 (.leaf 13762148400) (.leaf 13861738800))) (.node 14355541200 (.node 14151337200 (.leaf 14133834000) (.leaf 14200346160)) (.node 14466394800 (.leaf 14404039650) (.leaf 14549535000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15464077200 (.node 14952445200 (.node 14798955600 (.node 14743528800 (.leaf 14708257200) .empty) (.leaf 14937522600)) (.node 15131516400 (.leaf 15002187200) (.leaf 15310587600))) (.node 15668730000 (.node 15554775600 (.leaf 15480705240) (.leaf 15597101520)) (.node 15752296560 (.leaf 15679263600) (.leaf 15829894080))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14665931280 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13351338000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16586469900 (.node 16189664400 (.node 16090074000 (.node 16004488500 (.leaf 15962918400) .empty) (.leaf 16166150000)) (.node 16424808400 (.leaf 16356740400) (.leaf 16461759600))) (.node 16838661840 (.node 16731965250 (.leaf 16683466800) (.leaf 16761064320)) (.node 16993856880 (.leaf 16877460600) (.leaf 17036182800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17847429600 (.node 17459442000 (.node 17280370800 (.node 17265448200 (.leaf 17126881200) .empty) (.leaf 17330112800)) (.node 17653435800 (.leaf 17638513200) (.leaf 17792002800))) (.node 18080222160 (.node 17925027120 (.leaf 17882701200) (.leaf 17996655600)) (.node 18235417200 (.leaf 18157819680) (.leaf 18290844000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17071454400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19011392400 (.node 18752734000 (.node 18517590000 (.node 18494075600 (.leaf 18417999600) .empty) (.leaf 18684666000)) (.node 18914395500 (.leaf 18828810000) (.leaf 18955965600))) (.node 19321782480 (.node 19088989920 (.leaf 19059890850) (.leaf 19166587440)) (.node 19399380000 (.leaf 19364108400) (.leaf 19454806800))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 40040320320 (.node 39807527760 (.node 39680550000 (.node 19787367600 (.leaf 19608296400) .empty) (.leaf 39741015600)) (.node 39865725900 (.leaf 39843342000) (.leaf 39962722800))) (.node 40480039600 (.node 40221381200 (.leaf 40073576400) (.leaf 40447707300)) (.node 40572417600 (.leaf 40527068400) (.leaf 40593202650))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19593373800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18332414100 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 15907491600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10654736400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 41351310000 (.node 41126685600 (.node 41049088080 (.node 41012571600 (.leaf 40971490560) .empty) (.leaf 41071258800)) (.node 41256014800 (.leaf 41204283120) (.leaf 41320679400))) (.node 41514673200 (.node 41423382000 (.node 41385344000 (.leaf 41373586800) .empty) (.leaf 41454982800)) (.node 41736380400 (.leaf 41669868240) (.leaf 41813125200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 42549306800 (.node 42171267600 (.node 42068941200 (.node 42048156150 (.leaf 42008475600) .empty) (.leaf 42135453360)) (.node 42290648400 (.leaf 42193651500) (.leaf 42401502000))) (.node 42854994000 (.node 42775632900 (.leaf 42601038480) (.leaf 42807965200)) (.node 43066623600 (.leaf 42900343200) (.leaf 43299416160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 41902660800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 43782908400 (.node 43648605000 (.node 43556713200 (.node 43532208720 (.leaf 43454611200) .empty) (.leaf 43565464800)) (.node 43713269600 (.leaf 43701512400) (.leaf 43751307600))) (.node 44141050800 (.node 43997793840 (.leaf 43842598800) (.leaf 44064306000)) (.node 44230586400 (.leaf 44162118000) (.leaf 44376081750))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 45103558500 (.node 44618574000 (.node 44521577100 (.node 44499193200 (.leaf 44463378960) .empty) (.leaf 44548030800)) (.node 44877232400 (.leaf 44729427600) (.leaf 44928964080))) (.node 45394549200 (.node 45182919600 (.leaf 45135890800) (.leaf 45228268800)) (.node 45627341760 (.leaf 45549744240) (.leaf 45704939280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 44396866800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 43377013680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46170524400 (.node 46029438000 (.node 45893390400 (.node 45884638800 (.leaf 45860134320) .empty) (.leaf 45976530600)) (.node 46079233200 (.leaf 46041195200) (.leaf 46110834000))) (.node 46468976400 (.node 46364518200 (.leaf 46325719440) (.leaf 46392231600)) (.node 46558512000 (.leaf 46490043600) (.leaf 46704007350))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 47510845200 (.node 47205158000 (.node 46946499600 (.node 46875956400 (.leaf 46791304560) .empty) (.leaf 47057353200)) (.node 47431484100 (.leaf 47256889680) (.leaf 47463816400))) (.node 48080617200 (.node 47877669840 (.leaf 47722474800) (.leaf 47955267360)) (.node 48110462400 (.leaf 48090042000) (.leaf 48221316000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 46724792400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 48886437600 (.node 48692443800 (.node 48498450000 (.node 48438759600 (.leaf 48357363600) .empty) (.leaf 48653645040)) (.node 48796902000 (.leaf 48720157200) (.leaf 48817969200))) (.node 49203882000 (.node 49052718000 (.leaf 49031932950) (.leaf 49119230160)) (.node 49274425200 (.leaf 49228779600) (.leaf 49385278800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 50283192960 (.node 49838770800 (.node 49759409700 (.node 49717839600 (.leaf 49584815280) .empty) (.leaf 49791742000)) (.node 50050400400 (.leaf 49934004120) (.leaf 50205595440))) (.node 50549241600 (.node 50417967600 (.leaf 50408542800) (.leaf 50438388000)) (.node 50685289200 (.leaf 50632381800) (.leaf 50766685200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 49533083600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 48304456200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 45782536800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 51380643600 (.node 51145894800 (.node 51048082800 (.node 51020369400 (.leaf 50955704800) .empty) (.leaf 51124827600)) (.node 51291960720 (.leaf 51214363200) (.leaf 51359858550))) (.node 51713204400 (.node 51556705200 (.node 51531807600 (.leaf 51447155760) .empty) (.leaf 51602350800)) (.node 51912740880 (.leaf 51861009200) (.leaf 52045765200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 52960307400 (.node 52623370800 (.node 52533521040 (.node 52378326000 (.leaf 52119667600) .empty) (.leaf 52611118560)) (.node 52814812050 (.leaf 52736468400) (.leaf 52877167200))) (.node 53283630400 (.node 53094610800 (.leaf 53013214800) (.leaf 53154301200)) (.node 53376008400 (.leaf 53348295000) (.leaf 53542288800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52087335300 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54373690800 (.node 54041130000 (.node 53884630800 (.node 53859733200 (.leaf 53775081360) .empty) (.leaf 53930276400)) (.node 54240666480 (.leaf 54188934800) (.leaf 54295441200))) (.node 54861446640 (.node 54447593200 (.leaf 54415260900) (.leaf 54706251600)) (.node 54951296400 (.leaf 54939044160) (.leaf 55064394000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 55870214400 (.node 55482226800 (.node 55341140400 (.node 55288233000 (.leaf 55205092800) .empty) (.leaf 55422536400)) (.node 55676220600 (.leaf 55611556000) (.leaf 55740885200))) (.node 56212556400 (.node 56103006960 (.leaf 55947811920) (.leaf 56187658800)) (.node 56516860400 (.leaf 56369055600) (.leaf 56568592080))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 55142737650 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 53619886320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 57470663250 (.node 57156699600 (.node 56775518800 (.node 56743186500 (.leaf 56701616400) .empty) (.leaf 57034177200)) (.node 57266969760 (.leaf 57189372240) (.leaf 57392319600))) (.node 57750462000 (.node 57616158600 (.leaf 57533018400) (.leaf 57669066000)) (.node 58004146200 (.leaf 57810152400) (.leaf 58068810800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 59071112100 (.node 58696981200 (.node 58515584400 (.node 58430932560 (.leaf 58275737520) .empty) (.leaf 58547328840)) (.node 58951292400 (.leaf 58896517680) (.leaf 59029542000))) (.node 59620761200 (.node 59362102800 (.leaf 59103444400) (.leaf 59484625200)) (.node 59720245200 (.leaf 59653093500) (.leaf 59798588850))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 58198140000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 60720059400 (.node 60332071800 (.node 60138078000 (.node 60027224400 (.leaf 59944084200) .empty) (.leaf 60208621200)) (.node 60526065600 (.leaf 60396736400) (.leaf 60603663120))) (.node 61024906800 (.node 60843510000 (.leaf 60758858160) (.leaf 60914053200)) (.node 61279218000 (.leaf 61224443280) (.leaf 61331886000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 62155613520 (.node 61981019100 (.node 61690028400 (.node 61431370000 (.leaf 61399037700) .empty) (.leaf 61948686800)) (.node 62048170800 (.leaf 62022589200) (.leaf 62126514450))) (.node 62621198640 (.node 62466003600 (.leaf 62355150000) (.leaf 62536546800)) (.node 62776393680 (.leaf 62659997400) (.leaf 62853991200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 61357467600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 59827687920 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56623366800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 50826375600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 40738698000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 5 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 15131516400 =
      [0, 6983776800, 6983776800, 9311702400, 9311702400, 27935107200, 27935107200, 30263032800, 37246809600, 37246809600, 39574735200, 39574735200, 51214363200, 62853991200, 62853991200, 67509842400, 67509842400, 69837768000, 76821544800, 76821544800, 81477396000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 5 15131516400 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 5 20 phases = true := by
  decide +kernel

theorem exactSample_37_5 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 5 (by decide) 18623404800 15131516400 phases ?_ phasesBound witnessGap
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
