import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 731633760 (.node 465585120 (.node 107442720 (.node 51731680 (.leaf 29099070) .empty) (.leaf 338607360)) (.node 620780160 (.leaf 532097280) (.leaf 640179540))) (.node 1396755360 (.node 1097450640 (.node 1034633600 (.leaf 1002798720) .empty) (.leaf 1280359080)) (.node 1615854240 (.leaf 1474352880) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2593974240 (.node 2200947840 (.node 1969783200 (.node 1914072160 (.leaf 1891439550) .empty) (.leaf 2017535520)) (.node 2394437760 (.leaf 2327925600) (.leaf 2502520020))) (.node 2959791120 (.node 2865139200 (.leaf 2835836640) (.leaf 2896974080)) (.node 3259095840 (.leaf 3142699560) (.leaf 3336693360))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1662804000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4190266080 (.node 3828144320 (.node 3753780030 (.node 3525144480 (.leaf 3479636160) .empty) (.leaf 3776412640)) (.node 3879876000 (.leaf 3832123680) (.leaf 4063288320))) (.node 4698177120 (.node 4327202880 (.leaf 4256778240) (.leaf 4364860500)) (.node 4759314560 (.leaf 4727479680) (.leaf 4811046240))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5694464160 (.node 5341976640 (.node 5121436320 (.node 5005040040 (.leaf 4888643760) .empty) (.leaf 5199033840)) (.node 5616120510 (.leaf 5387484960) (.leaf 5690484800))) (.node 6052606560 (.node 5897411520 (.leaf 5742216480) (.leaf 5925628800)) (.node 6189543360 (.leaf 6119118720) (.leaf 6227200980))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4822131600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3478194720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7249825440 (.node 6867380520 (.node 6684472080 (.node 6673386720 (.leaf 6621655040) .empty) (.leaf 6750984240)) (.node 7050288960 (.leaf 6983776800) (.leaf 7061374320))) (.node 7787969280 (.node 7604556960 (.node 7556804640 (.leaf 7552825280) .empty) (.leaf 7759752000)) (.node 7981459200 (.leaf 7914947040) (.leaf 8051883840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8923714800 (.node 8613324720 (.node 8535727200 (.node 8523789120 (.leaf 8483995520) .empty) (.leaf 8546812560)) (.node 8846117280 (.leaf 8729721000) (.leaf 8912629440))) (.node 9466897440 (.node 9238188960 (.leaf 9112165920) (.leaf 9419145120)) (.node 9650309760 (.leaf 9622092480) (.leaf 9777287520))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8422858080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10592061480 (.node 10386129600 (.node 10285198560 (.node 9914224320 (.leaf 9906616720) .empty) (.leaf 10346336000)) (.node 10409153040 (.leaf 10398067680) (.leaf 10475665200))) (.node 10786055280 (.node 10763232480 (.leaf 10708457760) (.leaf 10774969920)) (.node 11174042880 (.leaf 11100529440) (.leaf 11232241020))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12248470080 (.node 11768957200 (.node 11639628000 (.node 11484432960 (.leaf 11329237920) .empty) (.leaf 11706140160)) (.node 12147539040 (.leaf 11843321490) (.leaf 12208676480))) (.node 12570798240 (.node 12338005680 (.leaf 12260408160) (.leaf 12454401960)) (.node 12637310400 (.leaf 12625572960) (.leaf 12648395760))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11281485600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9843799680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6560517600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13705661970 (.node 13346773440 (.node 13143826080 (.node 13094581500 (.leaf 13036383360) .empty) (.leaf 13191578400)) (.node 13568480640 (.leaf 13501968480) (.leaf 13631297680))) (.node 14200346160 (.node 14110810560 (.node 14071016960 (.leaf 14009879520) .empty) (.leaf 14122748640)) (.node 14487913440 (.leaf 14316742440) (.leaf 14499650880))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15568002450 (.node 15053918880 (.node 14956921980 (.node 14898723840 (.leaf 14865467760) .empty) (.leaf 14996741760)) (.node 15364308960 (.leaf 15209113920) (.leaf 15430821120))) (.node 15973151040 (.node 15872220000 (.leaf 15829894080) (.leaf 15933357440)) (.node 16062686640 (.leaf 15985089120) (.leaf 16162454880))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14644768320 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16940135520 (.node 16761064320 (.node 16507108800 (.node 16361991360 (.leaf 16350253920) .empty) (.leaf 16727808240)) (.node 16859082240 (.leaf 16819262460) (.leaf 16916259360))) (.node 17430342930 (.node 17226649440 (.leaf 17199262080) (.leaf 17293161600)) (.node 17734560480 (.leaf 17692234560) (.leaf 17835491520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 18778599840 (.node 18369449280 (.node 18041423400 (.node 18024795360 (.leaf 17925027120) .empty) (.leaf 18224331840)) (.node 18623404800 (.leaf 18590148720) (.leaf 18681602940))) (.node 19292683410 (.node 19061602560 (.leaf 18802476000) (.leaf 19155502080)) (.node 19515776280 (.leaf 19321782480) (.leaf 19554575040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17847429600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16179082920 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 20452489200 (.node 19787367600 (.node 19709770080 (.node 19697832000 (.leaf 19670971320) .empty) (.leaf 19761501760)) (.node 19903763880 (.leaf 19887135840) (.leaf 20231789760))) (.node 20664816480 (.node 20543943420 (.leaf 20485745280) (.leaf 20640940320)) (.node 20923943040 (.leaf 20755294560) (.leaf 21017842560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 22063561520 (.node 21623842240 (.node 21560172480 (.node 21416915520 (.leaf 21378116760) .empty) (.leaf 21572110560)) (.node 21749476320 (.leaf 21649708080) (.leaf 21766104360))) (.node 22406283900 (.node 22314829680 (.leaf 22094130240) (.leaf 22348085760)) (.node 22527156960 (.leaf 22503280800) (.leaf 22617635040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21184122960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 23512048560 (.node 23240457240 (.node 22880183040 (.node 22786283520 (.leaf 22729019040) .empty) (.leaf 23046463440)) (.node 23434451040 (.leaf 23279256000) (.leaf 23486182720))) (.node 23925902000 (.node 23628444840 (.leaf 23611816800) (.leaf 23635291680)) (.node 24177170160 (.leaf 23956470720) (.leaf 24210426240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 25296791520 (.node 24742523520 (.node 24542987040 (.node 24389497440 (.leaf 24365621280) .empty) (.leaf 24591359520)) (.node 25102797720 (.leaf 24908803920) (.leaf 25141596480))) (.node 25497632160 (.node 25356481920 (.leaf 25348523200) (.leaf 25474157280)) (.node 25788242480 (.leaf 25519884390) (.leaf 25818811200))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 24268624380 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 22680646560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19596900960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12782427840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 26965138200 (.node 26405327520 (.node 26227961760 (.node 26130964860 (.leaf 26072766720) .empty) (.leaf 26251837920)) (.node 26513847360 (.leaf 26453700000) (.leaf 26771144400))) (.node 27336497760 (.node 27210863680 (.node 27159132000 (.leaf 27003936960) .empty) (.leaf 27218822400)) (.node 27382224870 (.leaf 27359972640) (.leaf 27681151680))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 28633484880 (.node 28142033920 (.node 28090302240 (.node 27993305340 (.leaf 27935107200) .empty) (.leaf 28114178400)) (.node 28316040480 (.leaf 28267668000) (.leaf 28376187840))) (.node 29073204160 (.node 28866277440 (.leaf 28827478680) (.leaf 29021472480)) (.node 29198838240 (.leaf 29081162880) (.leaf 29222313120))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 27779912160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 30130008480 (.node 29952642720 (.node 29797447680 (.node 29642252640 (.leaf 29543492160) .empty) (.leaf 29855645820)) (.node 30004374400 (.leaf 29976518880) (.leaf 30071321280))) (.node 30689819160 (.node 30495825360 (.leaf 30178380960) (.leaf 30612221640)) (.node 30883812960 (.leaf 30728617920) (.leaf 30935544640))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 31918446560 (.node 31717986300 (.node 31504593120 (.node 31106905830 (.leaf 31061178720) .empty) (.leaf 31659788160)) (.node 31814983200 (.leaf 31792812480) (.leaf 31866714880))) (.node 32272400160 (.node 31992348960 (.leaf 31933661760) (.leaf 32040721440)) (.node 32552159640 (.leaf 32358165840) (.leaf 32590958400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 30943503360 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 29244565350 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 33655152960 (.node 33056543520 (.node 32923519200 (.node 32805843840 (.leaf 32797885120) .empty) (.leaf 32969246310)) (.node 33522128640 (.leaf 33366933600) (.leaf 33580326780))) (.node 33854689440 (.node 33780787040 (.node 33772828320 (.leaf 33677323680) .empty) (.leaf 33796002240)) (.node 34134740640 (.leaf 33903061920) (.leaf 34220506320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 35384469120 (.node 34785859680 (.node 34660225600 (.node 34537950720 (.leaf 34453298880) .empty) (.leaf 34668184320)) (.node 35074079040 (.leaf 34918884000) (.leaf 35229274080))) (.node 35658342720 (.node 35635168800 (.leaf 35517493440) (.leaf 35643127520)) (.node 36082846800 (.leaf 35765402400) (.leaf 72365230080))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 34414500120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 73025235360 (.node 72631278720 (.node 72553681200 (.node 72461975040 (.leaf 72412179840) .empty) (.leaf 72582269760)) (.node 72930583440 (.leaf 72747675000) (.leaf 72993400480))) (.node 73407253920 (.node 73296400320 (.leaf 73096863840) (.leaf 73387854540)) (.node 73689426720 (.leaf 73562448960) (.leaf 73976302400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74444610240 (.node 74274520320 (.node 74227570560 (.node 74222027880 (.leaf 74028034080) .empty) (.leaf 74260826640)) (.node 74377222920 (.leaf 74324315520) (.leaf 74416021680))) (.node 74887575840 (.node 74610015480 (.leaf 74493619200) (.leaf 74855740960)) (.node 75123528480 (.leaf 74959204320) (.leaf 75158740800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 73998935010 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 72398486160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 32675610240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 76123167120 (.node 75854560320 (.node 75551767200 (.node 75424789440 (.leaf 75269594400) .empty) (.leaf 75838642880)) (.node 76084368360 (.leaf 75890374560) (.leaf 76089911040))) (.node 76718081440 (.node 76355959680 (.node 76278362160 (.leaf 76186656000) .empty) (.leaf 76472355960)) (.node 76769813120 (.leaf 76749916320) (.leaf 76821544800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 77752715040 (.node 77386898160 (.node 77131934880 (.node 77112535500 (.leaf 77021081280) .empty) (.leaf 77287129920)) (.node 77700983360 (.leaf 77414107680) (.leaf 77716900800))) (.node 78048996480 (.node 77952251520 (.leaf 77946708840) (.leaf 77985507600)) (.node 78218300160 (.leaf 78140702640) (.leaf 78334696440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 76985868960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 79149470400 (.node 78848209440 (.node 78683885280 (.node 78632153600 (.leaf 78612256800) .empty) (.leaf 78839080320)) (.node 78974875980 (.leaf 78883421760) (.leaf 78994275360))) (.node 79579241280 (.node 79276448160 (.leaf 79249238640) (.leaf 79563323840)) (.node 79809049320 (.leaf 79615055520) (.leaf 79814592000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80710549920 (.node 80474597280 (.node 80203163040 (.node 80003043120 (.leaf 79911336960) .empty) (.leaf 80226135990)) (.node 80546225760 (.leaf 80494494080) (.leaf 80701420800))) (.node 81011810880 (.node 80837216460 (.leaf 80745762240) (.leaf 80856615840)) (.node 81425664320 (.leaf 81111579120) (.leaf 81441581760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 79847848080 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 78340822560 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82563761280 (.node 81773677440 (.node 81676932480 (.node 81671389800 (.leaf 81559558080) .empty) (.leaf 81710188560)) (.node 82088476470 (.leaf 81865383600) (.leaf 82408566240))) (.node 82973919600 (.node 82848285520 (.leaf 82699556940) (.leaf 82874151360)) (.node 83303922240 (.leaf 83288004800) (.leaf 83339736480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 84426101760 (.node 83727724080 (.node 83572529040 (.node 83539272960 (.leaf 83533730280) .empty) (.leaf 83636017920)) (.node 84099375360 (.leaf 83950816950) (.leaf 84270906720))) (.node 85150345280 (.node 84710626000 (.leaf 84561897420) (.leaf 84836260080)) (.node 85202076960 (.leaf 85166262720) (.leaf 85284239040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 83421898560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 86288442240 (.node 85590064560 (.node 85434869520 (.node 85401613440 (.leaf 85396070760) .empty) (.leaf 85498358400)) (.node 85961715840 (.leaf 85813157430) (.leaf 86133247200))) (.node 87012685760 (.node 86572966480 (.leaf 86424237900) (.leaf 86698600560)) (.node 87064417440 (.leaf 87028603200) (.leaf 87146579520))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 88875026240 (.node 87995587680 (.node 87360698880 (.node 87297210000 (.leaf 87263953920) .empty) (.leaf 87675497910)) (.node 88286578380 (.leaf 88150782720) (.leaf 88560941040))) (.node 89159550480 (.node 88926757920 (.leaf 88890943680) (.leaf 89120751720)) (.node 89857928160 (.leaf 89223039360) (.leaf 90789098400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 87258411240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 85318473240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81477396000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75250195020 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 26039510640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 4 22115293200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 28633484880 =
      [0, 10010080080, 10010080080, 13501968480, 15131516400, 17459442000, 17459442000, 39574735200, 39574735200, 48420852480, 52378326000, 58198140000, 58198140000, 69372182880, 69372182880, 73096863840, 79847848080, 82175773680, 89392343040, 104523859440, 104523859440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 4 28633484880 = 22115293200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 4 20 phases = true := by
  decide +kernel

theorem exactSample_47_4 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((22115293200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 4 (by decide) 22115293200 28633484880 phases ?_ phasesBound witnessGap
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
