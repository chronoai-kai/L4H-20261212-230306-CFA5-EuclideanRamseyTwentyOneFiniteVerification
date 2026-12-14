import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 798145920 (.node 507911040 (.node 266048640 (.node 155195040 (.leaf 54774720) .empty) (.leaf 465585120)) (.node 569048480 (.leaf 532097280) (.leaf 669278610))) (.node 1540012320 (.node 1474352880 (.node 1097450640 (.leaf 931170240) .empty) (.leaf 1504198080)) (.node 1629547920 (.leaf 1551950400) (.leaf 1735362720))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2457254800 (.node 2095133040 (.node 1999277280 (.node 1928852640 (.leaf 1920538620) .empty) (.leaf 2073970080)) (.node 2254412160 (.leaf 2211529320) (.leaf 2327925600))) (.node 2848285440 (.node 2638315680 (.leaf 2502520020) (.leaf 2760254640)) (.node 3059559360 (.leaf 2948705760) (.leaf 3259095840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4333523040 (.node 3724680960 (.node 3462789330 (.node 3362559200 (.leaf 3325608000) .empty) (.leaf 3591656640)) (.node 4267863600 (.leaf 3890961360) (.leaf 4297708800))) (.node 4528873440 (.node 4369337280 (.leaf 4345461120) (.leaf 4423058640)) (.node 4714049340 (.leaf 4655851200) (.leaf 4722363360))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5641796160 (.node 5250765520 (.node 5121436320 (.node 5005040040 (.leaf 4888643760) .empty) (.leaf 5219454240)) (.node 5431826400 (.leaf 5328363040) (.leaf 5553765360))) (.node 6094932480 (.node 5853070080 (.leaf 5742216480) (.leaf 6052606560)) (.node 6156069920 (.leaf 6119118720) (.leaf 6256300050))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4867480800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3301421760 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7216569360 (.node 7091219520 (.node 6518191680 (.node 6490804320 (.leaf 6479392920) .empty) (.leaf 7061374320)) (.node 7138971840 (.leaf 7127033760) (.leaf 7162848000))) (.node 7682154480 (.node 7515874080 (.node 7507560060 (.leaf 7449361920) .empty) (.leaf 7660991520)) (.node 7914947040 (.leaf 7798550760) (.leaf 8012964960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9049810770 (.node 8846117280 (.node 8435306880 (.node 8347276080 (.leaf 8225337120) .empty) (.leaf 8535727200)) (.node 8912629440 (.leaf 8888443200) (.leaf 8949580640))) (.node 9284315040 (.node 9227050560 (.leaf 9178678080) (.leaf 9272903640)) (.node 9854885040 (.leaf 9311702400) (.leaf 9920544480))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8121873760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10575433440 (.node 10309384800 (.node 10242872640 (.node 10010080080 (.leaf 9956358720) .empty) (.leaf 10301070780)) (.node 10454502240 (.leaf 10359268920) (.leaf 10475665200))) (.node 11140786800 (.node 10915384480 (.leaf 10592061480) (.leaf 10978007040)) (.node 11639628000 (.leaf 11329237920) (.leaf 11681953920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12714055200 (.node 12020561280 (.node 11843321490 (.node 11820688880 (.leaf 11743091360) .empty) (.leaf 11972188800)) (.node 12077825760 (.leaf 12066414360) (.leaf 12105213120))) (.node 12803590800 (.node 12749869440 (.leaf 12725993280) (.leaf 12785683680)) (.node 13036383360 (.leaf 12926833920) (.leaf 13094581500))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11706140160 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9932482560 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6385167360 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14345841510 (.node 13708895200 (.node 13368944160 (.node 13269175920 (.leaf 13248012960) .empty) (.leaf 13385572200)) (.node 13934297520 (.leaf 13771517760) (.leaf 14122748640))) (.node 14814072000 (.node 14614199600 (.node 14475464640 (.leaf 14433138720) .empty) (.leaf 14765699520)) (.node 14871336480 (.leaf 14859925080) (.leaf 14898723840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16041523680 (.node 15720344640 (.node 15579194400 (.node 15543380160 (.leaf 15519504000) .empty) (.leaf 15597101520)) (.node 15888092220 (.leaf 15829894080) (.leaf 15896406240))) (.node 16179082920 (.node 16140284160 (.leaf 16062686640) (.leaf 16162454880)) (.node 16502405920 (.leaf 16428503520) (.leaf 16727808240))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15507565920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17653435800 (.node 17407710320 (.node 17139352230 (.node 16916259360 (.leaf 16761064320) .empty) (.leaf 17226649440)) (.node 17559210240 (.leaf 17485307840) (.leaf 17607582720))) (.node 18372705120 (.node 18313014720 (.leaf 17899161280) (.leaf 18336890880)) (.node 18513855360 (.leaf 18390612240) (.leaf 18623404800))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 19295916640 (.node 18955965600 (.node 18856197360 (.node 18835034400 (.leaf 18689916960) .empty) (.leaf 18933794880)) (.node 19173641760 (.leaf 18972593640) (.leaf 19222014240))) (.node 19554575040 (.node 19521318960 (.leaf 19362863520) (.leaf 19530070560)) (.node 19932862950 (.leaf 19709770080) (.leaf 20020160160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18681602940 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16736559840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21202030080 (.node 21106525440 (.node 20446946520 (.node 20401093440 (.leaf 20352720960) .empty) (.leaf 20692672000)) (.node 21166215840 (.leaf 21130401600) (.leaf 21184122960))) (.node 21416915520 (.node 21300519240 (.leaf 21261720480) (.leaf 21307366080)) (.node 21483427680 (.leaf 21475113660) (.leaf 21628545120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 22503280800 (.node 22089427360 (.node 21967152480 (.node 21766104360 (.leaf 21749476320) .empty) (.leaf 22015524960)) (.node 22348085760 (.leaf 22156374240) (.leaf 22495112640))) (.node 23146231680 (.node 22813670880 (.leaf 22726373670) (.leaf 23072329280)) (.node 23240457240 (.leaf 23194604160) (.leaf 23434451040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21727305600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24210426240 (.node 23959726560 (.node 23900036160 (.node 23744841120 (.leaf 23686642980) .empty) (.leaf 23923912320)) (.node 23995540800 (.leaf 23977633680) (.leaf 24055231200))) (.node 24542987040 (.node 24422055840 (.leaf 24268624380) (.leaf 24520816320)) (.node 24760663200 (.leaf 24714810120) (.leaf 24809035680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 25865840000 (.node 25451986560 (.node 25288623360 (.node 25141596480 (.leaf 24949884960) .empty) (.leaf 25296791520)) (.node 25607181600 (.leaf 25519884390) (.leaf 25798893120))) (.node 26205791040 (.node 25988114880 (.leaf 25939742400) (.leaf 26033967960)) (.node 26480153700 (.leaf 26227961760) (.leaf 26538351840))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 24882938080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23486182720 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20278818560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13102895520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 54124270200 (.node 53878544720 (.node 53697483840 (.node 26771144400 (.leaf 26753237280) .empty) (.leaf 53833279500)) (.node 54007873920 (.leaf 53956142240) (.leaf 54081387360))) (.node 54406946880 (.node 54336522240 (.node 54261829440 (.leaf 54240666480) .empty) (.leaf 54369995680)) (.node 54600436800 (.leaf 54415260900) (.leaf 54783849120))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 55803702240 (.node 55238348880 (.node 54867415680 (.node 54861446640 (.leaf 54831601440) .empty) (.leaf 54939044160)) (.node 55404629280 (.leaf 55375530210) (.leaf 55766751040))) (.node 56180604480 (.node 55870214400 (.leaf 55827888480) (.leaf 56069750880)) (.node 56490994560 (.leaf 56335799520) (.leaf 56568592080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 54795787200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 57208771620 (.node 57046429440 (.node 56917780920 (.node 56801384640 (.leaf 56749652960) .empty) (.leaf 57034177200)) (.node 57163506400 (.leaf 57130032960) (.leaf 57200457600))) (.node 57589297920 (.node 57466506240 (.leaf 57393947520) (.leaf 57577359840)) (.node 57654957360 (.leaf 57625112160) (.leaf 57660926400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58863261600 (.node 58560261760 (.node 58169040930 (.node 58031859600 (.leaf 57979041120) .empty) (.leaf 58198140000)) (.node 58621399200 (.leaf 58597212960) (.leaf 58663725120))) (.node 59284505280 (.node 58974115200 (.leaf 58960006560) (.leaf 59129310240)) (.node 59420300940 (.leaf 59362102800) (.leaf 59543163680))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 57732554880 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 56626790220 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 60260016960 (.node 59923543680 (.node 59839940160 (.node 59827687920 (.leaf 59711291640) .empty) (.leaf 59905285440)) (.node 59993968320 (.leaf 59957017120) (.leaf 60187458240))) (.node 60526065600 (.node 60448468080 (.node 60418622880 (.leaf 60370870560) .empty) (.leaf 60454437120)) (.node 60825370320 (.leaf 60772551840) (.leaf 60962551650))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 62213811660 (.node 61753517280 (.node 61414909920 (.node 61353772480 (.leaf 61185644520) .empty) (.leaf 61656772320)) (.node 61922820960 (.leaf 61767625920) (.leaf 62155613520))) (.node 62621198640 (.node 62388406080 (.leaf 62336674400) (.leaf 62504802360)) (.node 62787479040 (.leaf 62698796160) (.leaf 62804982240))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 60991650720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 63618881040 (.node 63247947840 (.node 63212133600 (.node 63164381280 (.leaf 63053527680) .empty) (.leaf 63241978800)) (.node 63319576320 (.leaf 63283762080) (.leaf 63566062560))) (.node 64147283200 (.node 63785161440 (.leaf 63756062370) (.leaf 63979155240)) (.node 64415070720 (.leaf 64208420640) (.leaf 64450283040))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 65298313080 (.node 65065520520 (.node 64949124240 (.node 64716331680 (.leaf 64561136640) .empty) (.leaf 65007322380)) (.node 65181916800 (.leaf 65130185120) (.leaf 65281685040))) (.node 65774479680 (.node 65580989760 (.leaf 65492306880) (.leaf 65598492960)) (.node 65957892000 (.leaf 65847038400) (.leaf 66005644320))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 64547028000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 62980968960 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 59594895360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 66772665960 (.node 66412391760 (.node 66113087040 (.node 66077272800 (.leaf 66041458560) .empty) (.leaf 66359573280)) (.node 66549573090 (.leaf 66526940480) (.leaf 66578672160))) (.node 67340538720 (.node 67208581440 (.node 67199452320 (.leaf 66940793920) .empty) (.leaf 67243793760)) (.node 67742634960 (.leaf 67509842400) (.leaf 67800833100))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 68751402720 (.node 68374500480 (.node 68091823800 (.node 68075195760 (.leaf 67975427520) .empty) (.leaf 68285817600)) (.node 68567990400 (.leaf 68563535040) (.leaf 68640549120))) (.node 68906597760 (.node 68834969280 (.leaf 68829000240) (.leaf 68870783520)) (.node 69320451200 (.leaf 69052093110) (.leaf 69372182880))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 67923695840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 70717206560 (.node 70134049440 (.node 70002092160 (.node 69992963040 (.leaf 69734304640) .empty) (.leaf 70037304480)) (.node 70536145680 (.leaf 70303353120) (.leaf 70594343820))) (.node 70885334520 (.node 70851100320 (.leaf 70768938240) (.leaf 70868706480)) (.node 71357045760 (.leaf 71079328320) (.leaf 71361501120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 72527815360 (.node 71845603830 (.node 71664294240 (.node 71628480000 (.leaf 71622510960) .empty) (.leaf 71700108480)) (.node 72165693600 (.leaf 72113961920) (.leaf 72359687400))) (.node 72830815200 (.node 72786473760 (.leaf 72605412880) (.leaf 72795602880)) (.node 73096863840 (.leaf 72927560160) (.leaf 73329656400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 71434059840 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 69566176680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 74322087840 (.node 73678845240 (.node 73644611040 (.node 73562448960 (.leaf 73510717280) .empty) (.leaf 73662217200)) (.node 74155011840 (.leaf 73872839040) (.leaf 74227570560))) (.node 74493619200 (.node 74421990720 (.leaf 74416021680) (.leaf 74457804960)) (.node 74959204320 (.leaf 74639114550) (.leaf 75153198120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 76438121760 (.node 76006770840 (.node 75721070880 (.node 75624325920 (.leaf 75579984480) .empty) (.leaf 75890374560)) (.node 76181365260 (.leaf 76123167120) (.leaf 76304228000))) (.node 77209532400 (.node 76472355960 (.leaf 76455727920) (.leaf 77115598560)) (.node 77287129920 (.leaf 77251315680) (.leaf 77432625270))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 75398923600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 78683885280 (.node 78392894580 (.node 78270031840 (.node 78192434320 (.leaf 77946708840) .empty) (.leaf 78373495200)) (.node 78451092720 (.leaf 78417836640) (.leaf 78514581600))) (.node 78974875980 (.node 78916677840 (.leaf 78853188960) (.leaf 78949933920)) (.node 79231632480 (.leaf 79097738720) (.leaf 79249238640))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 80912042640 (.node 80158238160 (.node 80080640640 (.node 80044826400 (.leaf 80003043120) .empty) (.leaf 80116454880)) (.node 80546225760 (.leaf 80226135990) (.leaf 80740219560))) (.node 81211347360 (.node 81167005920 (.leaf 81063542560) (.leaf 81186405300)) (.node 81308092320 (.leaf 81244603440) (.leaf 81477396000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 79421061720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 77752715040 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73387854540 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 66035489520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 26693546880 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 6 23162859720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 70885334520 =
      [0, 0, 8962513560, 14782327560, 22115293200, 22348085760, 26771144400, 32474562120, 35966450520, 37130413320, 40040320320, 42368245920, 44812567800, 45976530600, 46791304560, 48304456200, 71467315920, 71467315920, 91836664920, 102428726400, 103010707800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 6 70885334520 = 23162859720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 6 20 phases = true := by
  decide +kernel

theorem exactSample_47_6 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((23162859720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 6 (by decide) 23162859720 70885334520 phases ?_ phasesBound witnessGap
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
