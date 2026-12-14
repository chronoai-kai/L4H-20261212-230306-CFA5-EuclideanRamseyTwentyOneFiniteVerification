import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 349188840 (.node 145495350 (.leaf 133024320) (.leaf 232792560)) (.node 432329040 (.leaf 411863760) .empty)) (.node 698377680 (.node 523783260 (.leaf 483492240) (.leaf 534053520)) (.node 931170240 (.leaf 902071170) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1396755360 (.node 1248614640 (.node 1163962800 (.leaf 1121636880) (.leaf 1206288720)) (.node 1290940560 (.leaf 1280359080) .empty)) (.node 1678556880 (.node 1507025520 (.leaf 1463267520) (.leaf 1629547920)) (.node 1804142340 (.leaf 1762572240) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1047566520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2211529320 (.node 2067745680 (.node 1895596560 (.leaf 1844433360) (.leaf 2036934900)) (.node 2194901280 (.leaf 2095133040) .empty)) (.node 2560718160 (.node 2494206000 (.leaf 2327925600) (.leaf 2524903920)) (.node 2793510720 (.leaf 2697654960) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3525144480 (.node 3259095840 (.node 3205374480 (.leaf 3142699560) (.leaf 3225839760)) (.node 3491888400 (.leaf 3317293980) .empty)) (.node 3724680960 (.node 3695581890 (.leaf 3601437840) .empty) (.node 3890961360 (.leaf 3885845040) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3026303280 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1829084400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4231347120 (.node 4084451280 (.node 4042125360 (.leaf 3999799440) (.leaf 4073869800)) (.node 4169103120 (.leaf 4126777200) .empty)) (.node 4556082960 (.node 4423058640 (.leaf 4256778240) (.leaf 4452157710)) (.node 4622595120 (.leaf 4566315600) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5287716720 (.node 4986661680 (.node 4830445620 (.leaf 4815130320) (.leaf 4888643760)) (.node 5246786160 (.leaf 5005040040) .empty)) (.node 5587021440 (.node 5354228880 (.leaf 5318414640) .empty) (.node 5819814000 (.leaf 5765039280) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4655851200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6318655200 (.node 6052606560 (.node 5998885200 (.leaf 5952838320) (.leaf 6019350480)) (.node 6285399120 (.leaf 6110804700) .empty)) (.node 6617959920 (.node 6394948560 (.leaf 6343597260) (.leaf 6518191680)) (.node 6684472080 (.leaf 6679355760) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7100173080 (.node 6920287920 (.node 6867380520 (.leaf 6835636080) (.leaf 6877962000)) (.node 7004939760 (.leaf 6962613840) .empty)) (.node 7298731440 (.node 7245668430 (.leaf 7216569360) .empty) (.node 7359826320 (.leaf 7349593680) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6750984240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5936210280 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3957473520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8040296880 (.node 7928640720 (.node 7682154480 (.leaf 7623956340) (.leaf 7798550760)) (.node 8014715280 (.leaf 8002244250) .empty)) (.node 8294766480 (.node 8123235120 (.leaf 8081227440) (.leaf 8147739600)) (.node 8613324720 (.leaf 8380532160) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9137107980 (.node 8846117280 (.node 8746349040 (.leaf 8720767440) (.leaf 8758820070)) (.node 9112165920 (.leaf 9078909840) .empty)) (.node 9411470640 (.node 9401238000 (.leaf 9311702400) .empty) (.node 9544494960 (.leaf 9462332880) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8679836880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10010080080 (.node 9840776400 (.node 9756124560 (.leaf 9713798640) (.leaf 9798450480)) (.node 9893683800 (.leaf 9883102320) .empty)) (.node 10153337040 (.node 10092242160 (.leaf 10081708560) (.leaf 10143104400)) (.node 10359268920 (.leaf 10242872640) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 10833807600 (.node 10741713840 (.node 10475665200 (.leaf 10442409120) (.leaf 10708457760)) (.node 10824854040 (.leaf 10808226000) .empty)) (.node 10996025040 (.node 10941250320 (.leaf 10874738160) .empty) (.node 11406835440 (.leaf 11174042880) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 10417467060 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9660891240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 11872420560 (.node 11602871280 (.node 11514278160 (.leaf 11473347600) (.leaf 11552330790)) (.node 11756024280 (.leaf 11625934320) .empty)) (.node 12204981360 (.node 12105213120 (.leaf 11930618700) (.leaf 12194748720)) (.node 12338005680 (.leaf 12308906610) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 12803590800 (.node 12676613040 (.node 12591961200 (.leaf 12549635280) (.leaf 12634287120)) (.node 12718938960 (.leaf 12687194520) .empty)) (.node 12936615120 (.node 12875219280 (.leaf 12870102960) .empty) (.node 13159626480 (.leaf 13036383360) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 12504286080 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 13618364760 (.node 13535224560 (.node 13443770340 (.leaf 13269175920) (.leaf 13501968480)) (.node 13601736720 (.leaf 13555689840) .empty)) (.node 14200346160 (.node 13789535760 (.leaf 13734761040) (.leaf 13967553600)) (.node 14266858320 (.leaf 14236160400) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 14916630960 (.node 14739444720 (.node 14693318640 (.leaf 14665931280) (.leaf 14724129420)) (.node 14910976080 (.leaf 14898723840) .empty)) (.node 14998492080 (.node 14988259440 (.leaf 14931979920) .empty) (.node 15131516400 (.leaf 15102417330) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 14549535000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 13235919840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 11431339920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7449361920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 15554775600 (.node 15470123760 (.node 15364308960 (.leaf 15323227920) (.leaf 15427797840)) (.node 15512449680 (.leaf 15480705240) .empty)) (.node 15829894080 (.node 15663613680 (.leaf 15597101520) (.leaf 15668730000)) (.node 16062686640 (.leaf 15858993150) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 16644668040 (.node 16411875480 (.node 16328735280 (.leaf 16295479200) (.leaf 16349200560)) (.node 16615568970 (.leaf 16528271760) .empty)) (.node 17029671120 (.node 16856920080 (.leaf 16761064320) (.leaf 16993856880)) (.node 17226649440 (.leaf 17060369040) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 16237281060 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 17725490640 (.node 17517640140 (.node 17459442000 (.leaf 17359673760) (.leaf 17486829360)) (.node 17710141680 (.leaf 17658978480) .empty)) (.node 18091307520 (.node 17925027120 (.leaf 17750432700) (.leaf 18047549520)) (.node 18219080880 (.leaf 18157819680) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 18623404800 (.node 18390612240 (.node 18305960400 (.leaf 18274215960) (.leaf 18348286320)) (.node 18507008520 (.leaf 18432938160) .empty)) (.node 19030791780 (.node 19020521520 (.leaf 18856197360) .empty) (.node 19122246000 (.leaf 19071082800) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 18263634480 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 17343045720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39807527760 (.node 19751553360 (.node 19421550720 (.leaf 19409079690) (.leaf 19720855440)) (.node 39670590960 (.leaf 19787367600) .empty)) (.node 40185815670 (.node 39874039920 (.leaf 39843342000) (.leaf 40173344640)) (.node 40472649360 (.leaf 40273112880) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 41119631280 (.node 40738698000 (.node 40564103580 (.leaf 40539161520) (.leaf 40574373840)) (.node 41087886840 (.leaf 40971490560) .empty)) (.node 41246609040 (.node 41204283120 (.leaf 41161957200) .empty) (.node 41320679400 (.leaf 41288934960) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 40523812560 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 41935916880 (.node 41844462660 (.node 41669868240 (.leaf 41437075680) (.leaf 41786264520)) (.node 41884753680 (.leaf 41869404720) .empty)) (.node 42534526320 (.node 42235221600 (.leaf 42135453360) (.leaf 42251849640)) (.node 42601038480 (.leaf 42565224240) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 43299416160 (.node 43183019880 (.node 42979326390 (.leaf 42833831040) (.leaf 43066623600)) (.node 43266160080 (.leaf 43245694800) .empty)) (.node 43532208720 (.node 43367884560 (.leaf 43357614300) .empty) (.node 43765001280 (.leaf 43735902210) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 42737975280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 41375814480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 19321782480 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 44167097520 (.node 44082445680 (.node 43997793840 (.leaf 43931281680) (.leaf 44040119760)) (.node 44124771600 (.leaf 44114190120) .empty)) (.node 44463378960 (.node 44271667440 (.leaf 44230586400) (.leaf 44297098560)) (.node 44596403280 (.leaf 44512387920) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 45028732320 (.node 44870765940 (.node 44683919280 (.leaf 44678264400) (.leaf 44696171520)) (.node 44928964080 (.leaf 44901576720) .empty)) (.node 45328037040 (.node 45161756640 (.leaf 45045360360) .empty) (.node 45394549200 (.leaf 45358734960) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 44662915440 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 46325719440 (.node 46059670800 (.node 45976530600 (.leaf 45860134320) (.leaf 46039205520)) (.node 46151125020 (.leaf 46092926880) .empty)) (.node 46558512000 (.node 46435268880 (.leaf 46358975520) (.leaf 46529412930)) (.node 46719676080 (.leaf 46658280240) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 47002934160 (.node 46907700840 (.node 46833630480 (.leaf 46791304560) (.leaf 46875956400)) (.node 46960608240 (.leaf 46918282320) .empty)) (.node 47256889680 (.node 47090609280 (.leaf 47065178160) .empty) (.node 47389914000 (.leaf 47285988750) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 46724792400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 45627341760 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 47992024080 (.node 47820492720 (.node 47664276660 (.leaf 47489682240) (.leaf 47722474800)) (.node 47968961040 (.leaf 47838871080) .empty)) (.node 48121547760 (.node 48071663640 (.leaf 48042564570) (.leaf 48080617200)) (.node 48420852480 (.leaf 48188059920) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 48886437600 (.node 48786669360 (.node 48761087760 (.leaf 48653645040) (.leaf 48770041320)) (.node 48853181520 (.leaf 48832716240) .empty)) (.node 49152486240 (.node 49119230160 (.leaf 48944635740) .empty) (.node 49352022720 (.leaf 49177428300) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 48598870320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 49796444880 (.node 49701211560 (.node 49518303120 (.leaf 49513186800) (.leaf 49584815280)) (.node 49754118960 (.leaf 49711793040) .empty)) (.node 50050400400 (.node 49881096720 (.leaf 49838770800) (.leaf 49934004120)) (.node 50183424720 (.leaf 50132562480) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 50848546320 (.node 50748778080 (.node 50457787380 (.leaf 50283192960) (.leaf 50515985520)) (.node 50836075290 (.leaf 50762471760) .empty)) (.node 50981570640 (.node 50915058480 (.leaf 50874127920) .empty) (.node 51214363200 (.leaf 51128597520) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 50193657360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 49451790960 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 47400146640 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 43926165360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 15297796800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 27 43 15131516400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (43 * (maximumGapScale / 10) : ℕ) 51214363200 =
      [0, 0, 1629547920, 1629547920, 7682154480, 7682154480, 12105213120, 12105213120, 18157819680, 18157819680, 23744841120, 23744841120, 30961410480, 30961410480, 46092926880, 46092926880, 48188059920, 48188059920, 58198140000, 59362102800, 59362102800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 43 51214363200 = 15131516400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 27 43 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 27 43 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 27 43 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 27 43 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 27 43 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 27 43 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 27 43 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 27 43 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 27 43 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 27 43 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 27 43 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 27 43 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 27 43 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 27 43 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 27 43 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 27 43 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 27 43 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 27 43 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 27 43 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 27 43 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 27 43 20 phases = true := by
  decide +kernel

theorem exactSample_27_43 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((43 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 27 43 (by decide) 15131516400 51214363200 phases ?_ phasesBound witnessGap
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
