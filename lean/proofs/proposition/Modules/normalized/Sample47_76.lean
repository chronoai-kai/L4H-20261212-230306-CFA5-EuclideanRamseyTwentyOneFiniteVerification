import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 888844320 (.node 552882330 (.node 465585120 (.node 332560800 (.leaf 232792560) .empty) (.leaf 501399360)) (.node 775975200 (.leaf 659578920) (.leaf 872972100))) (.node 1529779680 (.node 1197218880 (.node 1097450640 (.leaf 982901920) .empty) (.leaf 1396755360)) (.node 1725403680 (.leaf 1551950400) (.leaf 1745944200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2394437760 (.node 2069267200 (.node 2031644160 (.node 1962108720 (.leaf 1862340480) .empty) (.leaf 2041411680)) (.node 2220482880 (.leaf 2095133040) (.leaf 2327925600))) (.node 2769006240 (.node 2638315680 (.leaf 2618916300) (.leaf 2726998560)) (.node 2939006070 (.leaf 2832309480) (.leaf 3155632480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1752791040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3957473520 (.node 3724680960 (.node 3602158560 (.node 3591656640 (.leaf 3259095840) .empty) (.leaf 3698815120)) (.node 3918674760 (.leaf 3760495200) (.leaf 3939566400))) (.node 4317243840 (.node 4147940160 (.leaf 4132067940) (.leaf 4241997760)) (.node 4456314720 (.leaf 4345461120) (.leaf 4500656160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5431826400 (.node 5221204560 (.node 4984499520 (.node 4957112160 (.leaf 4785180400) .empty) (.leaf 5005040040)) (.node 5328363040 (.leaf 5290740000) (.leaf 5354228880))) (.node 5658649920 (.node 5587021440 (.leaf 5479578720) (.leaf 5653533600)) (.node 6085862640 (.leaf 5871545680) (.leaf 6091405320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4655851200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3174444000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7391163780 (.node 6850752480 (.node 6518191680 (.node 6433539840 (.leaf 6414728320) .empty) (.leaf 6673386720)) (.node 7198662240 (.leaf 6983776800) (.leaf 7216569360))) (.node 7715410560 (.node 7576339680 (.node 7501093600 (.leaf 7449361920) .empty) (.leaf 7604556960)) (.node 7914947040 (.leaf 7759752000) (.leaf 8161433280))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8904315420 (.node 8587458880 (.node 8580068640 (.node 8527559040 (.leaf 8264135880) .empty) (.leaf 8584225650)) (.node 8719139520 (.leaf 8690922240) (.leaf 8846117280))) (.node 9344958480 (.node 8917745760 (.leaf 8912629440) (.leaf 9078909840)) (.node 9673824160 (.leaf 9360711360) (.leaf 9692635680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8188820640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10760189440 (.node 10475665200 (.node 10209616560 (.node 10109848320 (.leaf 9932482560) .empty) (.leaf 10457758080)) (.node 10650259620 (.leaf 10636829280) (.leaf 10708457760))) (.node 10970349390 (.node 10863652800 (.leaf 10835435520) (.leaf 10967116160)) (.node 11290439160 (.leaf 10974506400) (.leaf 11393141760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12338005680 (.node 12053481440 (.node 11950018080 (.node 11839164480 (.leaf 11794823040) .empty) (.leaf 11978235360)) (.node 12163411260 (.leaf 12105213120) (.leaf 12176841600))) (.node 12881188320 (.node 12687194520 (.leaf 12355912800) (.leaf 12703822560)) (.node 13121035200 (.leaf 13036383360) (.leaf 13139846720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11420529120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9777287520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6198101910 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14233602240 (.node 14094531360 (.node 13967553600 (.node 13901041440 (.leaf 13895925120) .empty) (.leaf 14074996320)) (.node 14226212000 (.leaf 14122748640) (.leaf 14229445230))) (.node 14624850240 (.node 14549535000 (.node 14286111840 (.leaf 14263835040) .empty) (.leaf 14597462880)) (.node 15053918880 (.leaf 14898723840) (.leaf 15098260320))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15829894080 (.node 15422507100 (.node 15312577280 (.node 15237331200 (.leaf 15209113920) .empty) (.leaf 15364308960)) (.node 15615008640 (.leaf 15597101520) (.leaf 15635900280))) (.node 16295479200 (.node 15962918400 (.leaf 15855759920) (.leaf 16140284160)) (.node 16398942560 (.leaf 16380131040) (.leaf 16615568970))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15119264160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17485307840 (.node 17226649440 (.node 16942125200 (.node 16827576480 (.leaf 16727808240) .empty) (.leaf 17160137280)) (.node 17381844480 (.leaf 17334092160) (.leaf 17459442000))) (.node 17829171360 (.node 17592466320 (.leaf 17522930880) (.leaf 17808630840)) (.node 18024795360 (.leaf 17856558720) (.leaf 18028490480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 19053175680 (.node 18681602940 (.node 18571673120 (.node 18468209760 (.leaf 18357356160) .empty) (.leaf 18665730720)) (.node 18874104480 (.leaf 18856197360) (.leaf 18894996120))) (.node 19554575040 (.node 19222014240 (.leaf 19088989920) (.leaf 19321782480)) (.node 19658038400 (.leaf 19639226880) (.leaf 19864965120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18157819680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16722265560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 20718537840 (.node 20175355200 (.node 20044664640 (.node 20020160160 (.leaf 19981361400) .empty) (.leaf 20086672320)) (.node 20485745280 (.leaf 20194754580) (.leaf 20593188000))) (.node 20851562160 (.node 20772259200 (.leaf 20744403680) (.leaf 20782026720)) (.node 20951330400 (.leaf 20877816960) (.leaf 21033492480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 21934232320 (.node 21494513040 (.node 21283891200 (.node 21261720480 (.leaf 21067726680) .empty) (.leaf 21416915520)) (.node 21830768960 (.leaf 21716220240) (.leaf 21924826560))) (.node 22260788550 (.node 22037695680 (.leaf 21940698780) (.leaf 22154091960)) (.node 22348085760 (.leaf 22312271520) (.leaf 22481110080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21060879840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 23434451040 (.node 23124060960 (.node 23020597600 (.node 22917134240 (.leaf 22580878320) .empty) (.leaf 23067626400)) (.node 23279256000 (.leaf 23240457240) (.leaf 23345768160))) (.node 23977633680 (.node 23628444840 (.leaf 23453850420) (.leaf 23667243600)) (.node 24041122560 (.leaf 24031355040) (.leaf 24106962880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 25183922400 (.node 24542987040 (.node 24326822520 (.node 24292588320 (.leaf 24265200960) .empty) (.leaf 24520816320)) (.node 24753608880 (.leaf 24646912290) (.leaf 24975316080))) (.node 25740205920 (.node 25407645120 (.leaf 25296791520) (.leaf 25607181600)) (.node 25803217440 (.leaf 25750438560) (.leaf 25839974160))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 24210426240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 22491342720 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19874664810 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13468712400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 27469522080 (.node 26712946260 (.node 26604864000 (.node 26538351840 (.leaf 26383156800) .empty) (.leaf 26636369760)) (.node 27236729520 (.leaf 26926339440) (.leaf 27290450880))) (.node 28226097900 (.node 27906008130 (.node 27585918360 (.leaf 27496909440) .empty) (.leaf 28012704720)) (.node 28400692320 (.leaf 28334180160) (.leaf 28555887360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 58624926360 (.node 58301603360 (.node 29009534400 (.node 28866277440 (.leaf 28666740960) .empty) (.leaf 29099070000)) (.node 58452095520 (.leaf 58405066720) (.leaf 58508530080))) (.node 58838319540 (.node 58730237280 (.leaf 58663725120) (.leaf 58818920160)) (.node 59129310240 (.leaf 59051712720) (.leaf 59362102800))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 28612321920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 59927456160 (.node 59649670080 (.node 59491432000 (.node 59425591680 (.leaf 59415824160) .empty) (.leaf 59594895360)) (.node 59711291640 (.leaf 59677057440) (.leaf 59905285440))) (.node 60359785200 (.node 60138078000 (.leaf 60060480480) (.leaf 60354534240)) (.node 60577797280 (.leaf 60568391520) (.leaf 60681260640))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 61711191360 (.node 61124675040 (.node 60955836480 (.node 60904353510 (.leaf 60797656920) .empty) (.leaf 60991650720)) (.node 61187686560 (.leaf 61134907680) (.leaf 61224443280))) (.node 62097415380 (.node 61922820960 (.leaf 61767625920) (.leaf 61989333120)) (.node 62621198640 (.leaf 62310808560) (.leaf 62674920000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 60792114240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 59387968640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 63785161440 (.node 63397173840 (.node 62970387480 (.node 62908765920 (.leaf 62881378560) .empty) (.leaf 63290477250)) (.node 63618881040 (.leaf 63610567020) (.leaf 63718649280))) (.node 64250746560 (.node 63996791040 (.node 63940356480 (.leaf 63827487360) .empty) (.leaf 64051210080)) (.node 64483539120 (.leaf 64394003520) (.leaf 64573074720))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 65996690760 (.node 65248428960 (.node 65026721760 (.node 64970287200 (.leaf 64915868160) .empty) (.leaf 65181916800)) (.node 65569904400 (.leaf 65356511220) (.leaf 65676600990))) (.node 66869662860 (.node 66113087040 (.leaf 66085699680) (.leaf 66656269680)) (.node 66977745120 (.leaf 66946239360) (.leaf 67044257280))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 64716331680 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 68607293040 (.node 67975427520 (.node 67742634960 (.node 67393446120 (.leaf 67255886880) .empty) (.leaf 67832170560)) (.node 68285817600 (.leaf 68174964000) (.leaf 68398686720))) (.node 69317408160 (.node 68935696830 (.leaf 68829000240) (.leaf 69255786600)) (.node 69372182880 (.leaf 69344795520) (.leaf 69551254080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 70562011520 (.node 70303353120 (.node 70148158080 (.node 70128758700 (.leaf 69915365520) .empty) (.leaf 70236840960)) (.node 70458548160 (.leaf 70342151880) (.leaf 70514982720))) (.node 71234523360 (.node 71091266400 (.leaf 71001730800) (.leaf 71101499040)) (.node 71321820570 (.leaf 71270337600) (.leaf 71428517160))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 69604975440 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 67199452320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 62853991200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 72298717920 (.node 71866388880 (.node 71657782560 (.node 71648376800 (.leaf 71544913440) .empty) (.leaf 71751840160)) (.node 72088096080 (.leaf 71871639840) (.leaf 72165693600))) (.node 72631278720 (.node 72521729280 (.node 72514882440 (.leaf 72320888640) .empty) (.leaf 72549116640)) (.node 72731046960 (.leaf 72704792160) (.leaf 72734742080))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 73495936800 (.node 73096863840 (.node 72864071280 (.node 72838205440 (.leaf 72810349920) .empty) (.leaf 72989421120)) (.node 73387854540 (.leaf 73174461360) (.leaf 73407253920))) (.node 73774078560 (.node 73601247720 (.leaf 73562448960) (.leaf 73717644000)) (.node 73943382240 (.leaf 73924570720) (.leaf 74028034080))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 72800582400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74916878400 (.node 74687613000 (.node 74529433440 (.node 74493619200 (.leaf 74360594880) .empty) (.leaf 74580916410)) (.node 74804009280 (.leaf 74726411760) (.leaf 74901006180))) (.node 75557813760 (.node 75225252960 (.leaf 75010936000) (.leaf 75424789440)) (.node 75753437760 (.leaf 75579984480) (.leaf 75773978280))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76422471840 (.node 76123167120 (.node 76059678240 (.node 75990142800 (.leaf 75890374560) .empty) (.leaf 76097301280)) (.node 76248516960 (.leaf 76200764640) (.leaf 76355959680))) (.node 76860343560 (.node 76646950380 (.leaf 76640483920) (.leaf 76755032640)) (.node 77183666560 (.leaf 76967040150) (.leaf 77202478080))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75780825120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74260826640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 77985507600 (.node 77752715040 (.node 77630192640 (.node 77619690720 (.leaf 77442324960) .empty) (.leaf 77726849200)) (.node 77946708840 (.leaf 77788529280) (.leaf 77967600480))) (.node 78345277920 (.node 78270031840 (.leaf 78160102020) (.leaf 78334696440)) (.node 78463344960 (.leaf 78373495200) (.leaf 78484348800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 79353163890 (.node 79033074120 (.node 78957758880 (.node 78813214480 (.leaf 78683885280) .empty) (.leaf 78985146240)) (.node 79318774080 (.leaf 79249238640) (.leaf 79349006880))) (.node 79615055520 (.node 79459860480 (.leaf 79356397120) (.leaf 79507612800)) (.node 79686684000 (.leaf 79681567680) (.leaf 80113896720))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 78528690240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 81419197860 (.node 81011810880 (.node 80701420800 (.node 80546225760 (.leaf 80461573920) .empty) (.leaf 80878786560)) (.node 81244603440 (.leaf 81226696320) (.leaf 81405767520))) (.node 81632591040 (.node 81529127680 (.leaf 81477396000) (.leaf 81604373760)) (.node 81787786080 (.leaf 81743444640) (.leaf 81942981120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 82932349500 (.node 82615492960 (.node 82608102720 (.node 82292169960 (.leaf 82216854720) .empty) (.leaf 82612259730)) (.node 82747173600 (.leaf 82718956320) (.leaf 82874151360))) (.node 83388745440 (.node 83106943920 (.leaf 82945779840) (.leaf 83372992560)) (.node 83720669760 (.leaf 83701858240) (.leaf 83805321600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 82189467360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 80442762400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 77287129920 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 71434059840 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 26326722240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 76 25141596480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (76 * (maximumGapScale / 10) : ℕ) 66113087040 =
      [0, 15829894080, 15829894080, 25607181600, 25607181600, 50748778080, 50748778080, 60526065600, 60526065600, 80080640640, 80080640640, 86133247200, 86133247200, 89392343040, 89392343040, 92651438880, 92651438880, 102428726400, 102428726400, 108946918080, 108946918080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 76 66113087040 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 76 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 76 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 76 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 76 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 76 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 76 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 76 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 76 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 76 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 76 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 76 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 76 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 76 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 76 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 76 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 76 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 76 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 76 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 76 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 76 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 76 20 phases = true := by
  decide +kernel

theorem exactSample_47_76 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 76 (by decide) 25141596480 66113087040 phases ?_ phasesBound witnessGap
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
