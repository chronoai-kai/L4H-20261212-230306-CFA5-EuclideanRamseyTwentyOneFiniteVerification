import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 894413520 (.node 620780160 (.node 365816880 (.node 232792560 (.leaf 21162960) .empty) (.leaf 465585120)) (.node 825355440 (.leaf 780539760) (.leaf 864658080))) (.node 1241560320 (.node 1034633600 (.leaf 931170240) (.leaf 1163962800)) (.node 1363499280 (.leaf 1319157840) (.leaf 1383061680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2627230320 (.node 2052807120 (.node 1978736760 (.leaf 1862340480) (.leaf 1995364800)) (.node 2457254800 (.leaf 2095133040) (.leaf 2560718160))) (.node 3126071520 (.node 2871108240 (.leaf 2793510720) (.leaf 3026303280)) (.node 3284961680 (.leaf 3280258800) (.leaf 3491888400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4500656160 (.node 4123753920 (.node 4006482480 (.node 3879876000 (.leaf 3724680960) .empty) (.leaf 4084451280)) (.node 4293729440 (.leaf 4190266080) (.leaf 4423058640))) (.node 4655851200 (.node 4622595120 (.leaf 4578253680) (.leaf 4642157520)) (.node 5121436320 (.leaf 4811046240) (.leaf 5237832600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6285399120 (.node 5819814000 (.node 5311902960 (.leaf 5254460640) (.leaf 5716350640)) (.node 6052606560 (.leaf 5886326160) (.leaf 6130204080))) (.node 6884008560 (.node 6544057520 (.leaf 6539354640) (.leaf 6750984240)) (.node 7138971840 (.leaf 6983776800) (.leaf 7265578320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5244679440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3624912720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8070142080 (.node 7837349520 (.node 7759752000 (.node 7682154480 (.leaf 7449361920) .empty) (.leaf 7766806320)) (.node 7901253360 (.leaf 7881690960) (.leaf 7914947040))) (.node 8513556480 (.node 8496928440 (.leaf 8380532160) (.leaf 8503775280)) (.node 8975446480 (.leaf 8570998800) (.leaf 9078909840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10242872640 (.node 9777287520 (.node 9511238880 (.leaf 9389299920) (.leaf 9544494960)) (.node 9803153360 (.leaf 9798450480) (.leaf 10143104400))) (.node 10708457760 (.node 10398067680 (.leaf 10377647280) (.leaf 10641945600)) (.node 11018847840 (.leaf 10941250320) (.leaf 11025902160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9311702400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12234542320 (.node 11762871120 (.node 11639628000 (.node 11329237920 (.leaf 11225774560) .empty) (.leaf 11756024280)) (.node 11830094640 (.leaf 11772652320) (.leaf 11872420560))) (.node 12648395760 (.node 12365393040 (.leaf 12338005680) (.leaf 12570798240)) (.node 12803590800 (.leaf 12770334720) (.leaf 13057546320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14277943680 (.node 13851157320 (.node 13501968480 (.leaf 13402200240) (.leaf 13636743120)) (.node 13967553600 (.leaf 13901041440) (.leaf 14200346160))) (.node 14588333760 (.node 14399882640 (.leaf 14284998000) (.leaf 14484870400)) (.node 15021966960 (.leaf 14898723840) (.leaf 15089190480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13062249200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11140786800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7382849760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16316642160 (.node 15829894080 (.node 15624488880 (.node 15597101520 (.leaf 15397565040) .empty) (.leaf 15752296560)) (.node 16029430560 (.leaf 15907491600) (.leaf 16062686640))) (.node 16748812080 (.node 16661296080 (.leaf 16321345040) (.leaf 16735198480)) (.node 17110253160 (.leaf 16761064320) (.leaf 17160137280))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18157819680 (.node 17658978480 (.node 17537039520 (.leaf 17459442000) (.leaf 17544093840)) (.node 17847429600 (.leaf 17743966240) (.leaf 17950892960))) (.node 18856197360 (.node 18656660880 (.leaf 18390612240) (.leaf 18771545520)) (.node 19011392400 (.leaf 18883584720) (.leaf 19088989920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17226649440 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20020160160 (.node 19580440880 (.node 19486106640 (.node 19321782480 (.leaf 19288526400) .empty) (.leaf 19575738000)) (.node 19994294320 (.leaf 19920391920) (.leaf 20007907920))) (.node 20485745280 (.node 20408147760 (.leaf 20369349000) (.leaf 20419233120)) (.node 20796135360 (.leaf 20718537840) (.leaf 20803189680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22030641360 (.node 21416915520 (.node 21184122960 (.leaf 21106525440) (.leaf 21209988800)) (.node 21882500640 (.leaf 21649708080) (.leaf 21915756720))) (.node 22348085760 (.node 22142680560 (.leaf 22115293200) (.leaf 22270488240)) (.node 22547622240 (.leaf 22425683280) (.leaf 22580878320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20918074320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19166587440 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23744841120 (.node 23253390160 (.node 23119976880 (.node 22839536720 (.leaf 22834833840) .empty) (.leaf 23179487760)) (.node 23628444840 (.leaf 23512048560) (.leaf 23667243600))) (.node 24062285520 (.node 23977633680 (.leaf 23822438640) (.leaf 24055231200)) (.node 24365621280 (.leaf 24177170160) (.leaf 24443218800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 25529584080 (.node 25174852560 (.node 24908803920 (.leaf 24676011360) (.leaf 24986401440)) (.node 25296791520 (.leaf 25289737200) (.leaf 25374389040))) (.node 25839974160 (.node 25684779120 (.leaf 25607181600) (.leaf 25806718080)) (.node 26093929680 (.leaf 26004298320) (.leaf 26098632560))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 24469084640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27081534480 (.node 26804400480 (.node 26606820240 (.leaf 26512486000) (.leaf 26771144400)) (.node 26926339440 (.leaf 26887540680) (.leaf 27003936960))) (.node 27436266000 (.node 27314327040 (.leaf 27236729520) (.leaf 27321381360)) (.node 27702314640 (.leaf 27624717120) (.leaf 27935107200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 57085908880 (.node 56502079920 (.node 56258202000 (.leaf 56103006960) (.leaf 56335799520)) (.node 57034177200 (.leaf 56672055440) (.leaf 57076503120))) (.node 57499762320 (.node 57150573480 (.leaf 57133945440) (.leaf 57266969760)) (.node 57746248560 (.leaf 57732554880) (.leaf 57765810960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 56003238720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 26379072720 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22745202480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15131516400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 58430932560 (.node 58234896720 (.node 58094676640 (.node 57965347440 (.leaf 57887749920) .empty) (.leaf 58198140000)) (.node 58303954800 (.leaf 58301603360) (.leaf 58348770480))) (.node 58896517680 (.node 58663725120 (.leaf 58508530080) (.leaf 58763493360)) (.node 59129310240 (.leaf 59108147280) (.leaf 59245706520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 60345004720 (.node 59931151280 (.node 59517297840 (.leaf 59362102800) (.leaf 59761175760)) (.node 60293273040 (.leaf 60060480480) (.leaf 60335598960))) (.node 61069248240 (.node 60758858160 (.leaf 60393041280) (.leaf 60991650720)) (.node 61224443280 (.leaf 61146845760) (.leaf 61346965680))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 59262334560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 62155613520 (.node 61690028400 (.node 61563050640 (.node 61560699200 (.leaf 61457235840) .empty) (.leaf 61607866320)) (.node 61922820960 (.leaf 61767625920) (.leaf 62022589200))) (.node 62521430400 (.node 62388406080 (.leaf 62210388240) (.leaf 62504802360)) (.node 62776393680 (.leaf 62621198640) (.leaf 62790502320))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 64173149040 (.node 63594694800 (.node 63319576320 (.leaf 63190247120) (.leaf 63552368880)) (.node 63652137120 (.leaf 63604100560) (.leaf 64017954000))) (.node 64483539120 (.node 64328344080 (.leaf 64250746560) (.leaf 64405941600)) (.node 64649819520 (.leaf 64606061520) (.leaf 64716331680))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 63020271600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 61390723680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 65469484080 (.node 65181916800 (.node 64949124240 (.node 64866962160 (.leaf 64822146480) .empty) (.leaf 65026721760)) (.node 65337111840 (.leaf 65281685040) (.leaf 65414709360))) (.node 65880294480 (.node 65763898200 (.leaf 65647501920) (.leaf 65780526240)) (.node 66049598160 (.leaf 66035489520) (.leaf 66279367440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 67665037440 (.node 66863196400 (.node 66811464720 (.leaf 66578672160) (.leaf 66853790640)) (.node 67432244880 (.leaf 67277049840) (.leaf 67509842400))) (.node 67975427520 (.node 67742634960 (.leaf 67718130480) (.leaf 67908915360)) (.node 68208220080 (.leaf 68081242320) (.leaf 68285817600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 66449342960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 69139390320 (.node 68728579920 (.node 68596207680 (.leaf 68540780880) (.leaf 68673805200)) (.node 69022994040 (.leaf 68906597760) (.leaf 69039622080))) (.node 69538463280 (.node 69308694000 (.leaf 69294585360) (.leaf 69331101840)) (.node 69837768000 (.leaf 69708438800) (.leaf 70037304480))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 70977226320 (.node 70536145680 (.node 70122292240 (.leaf 70112886480) (.leaf 70303353120)) (.node 70768938240 (.leaf 70691340720) (.leaf 70924133280))) (.node 71340338160 (.node 71168011200 (.leaf 71001730800) (.leaf 71234523360)) (.node 71544913440 (.leaf 71467315920) (.leaf 71751840160))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 70070560560 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 68441012640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 64819795040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 72553681200 (.node 72243291120 (.node 71987675760 (.node 71932901040 (.leaf 71855303520) .empty) (.leaf 72165693600)) (.node 72298717920 (.leaf 72282089880) (.leaf 72398486160))) (.node 72967534640 (.node 72590197680 (.leaf 72567789840) (.leaf 72797559120)) (.node 73296400320 (.leaf 73096863840) (.leaf 73329656400))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 74493619200 (.node 74089295280 (.node 73950436560 (.leaf 73795241520) (.leaf 74028034080)) (.node 74377222920 (.leaf 74260826640) (.leaf 74427107040))) (.node 75010936000 (.node 74726411760 (.leaf 74599434000) (.leaf 74804009280)) (.node 75114399360 (.leaf 75058972560) (.leaf 75424789440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 73381388080 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 76555496160 (.node 76056654960 (.node 75826885680 (.node 75812777040 (.leaf 75657582000) .empty) (.leaf 75849293520)) (.node 76355959680 (.leaf 76226630480) (.leaf 76451815440))) (.node 77209532400 (.node 76640483920 (.leaf 76588752240) (.leaf 77054337360)) (.node 77348391120 (.leaf 77287129920) (.leaf 77519922480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 78476958560 (.node 77985507600 (.node 77752715040 (.leaf 77686202880) (.leaf 77858529840)) (.node 78270031840 (.leaf 78063105120) (.leaf 78373495200))) (.node 79085981520 (.node 78761482800 (.leaf 78683885280) (.leaf 78916677840)) (.node 79315750800 (.leaf 79108389360) (.leaf 79485726320))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 77636318760 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 75502386960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 80779018320 (.node 80313433200 (.node 79847848080 (.node 79814592000 (.leaf 79710911280) .empty) (.leaf 79899579760)) (.node 80468628240 (.leaf 80460460080) (.leaf 80546225760))) (.node 81117625680 (.node 80945298720 (.leaf 80895414600) (.leaf 81011810880)) (.node 81322200960 (.leaf 81244603440) (.leaf 81632591040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 82970007120 (.node 82345077360 (.node 82020578640 (.leaf 81942981120) (.leaf 82175773680)) (.node 82574846640 (.leaf 82408566240) (.leaf 82874151360))) (.node 83572529040 (.node 83106943920 (.leaf 83073687840) (.leaf 83158675600)) (.node 83986382480 (.leaf 83719555920) (.leaf 84038114160))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 81736054400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 85279674480 (.node 84799980720 (.node 84570211440 (.leaf 84270906720) (.leaf 84581296800)) (.node 84995150240 (.leaf 84891686880) (.leaf 85202076960))) (.node 85822857120 (.node 85512467040 (.leaf 85434869520) (.leaf 85604173200)) (.node 86133247200 (.leaf 85833942480) (.leaf 86229102960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 87530002560 (.node 87245478320 (.node 86417771440 (.leaf 86366039760) (.leaf 86831624880)) (.node 87330466080 (.leaf 87297210000) (.leaf 87413606280))) (.node 88150782720 (.node 87840392640 (.leaf 87829307280) (.leaf 88059076560)) (.node 88383575280 (.leaf 88228380240) (.leaf 88461172800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 86332783680 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 84154510440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 79615055520 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 71799876720 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 57810152400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 52 7 26072766720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 21416915520 =
      [0, 9311702400, 9311702400, 12338005680, 12338005680, 38410772400, 38410772400, 42135453360, 51447155760, 51447155760, 54939044160, 54939044160, 71700108480, 87530002560, 87530002560, 94280986800, 94280986800, 98005667760, 107084577600, 107084577600, 113602769280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 7 21416915520 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 52 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 52 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 52 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 52 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 52 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 52 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 52 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 52 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 52 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 52 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 52 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 52 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 52 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 52 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 52 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 52 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 52 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 52 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 52 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 52 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 52 7 20 phases = true := by
  decide +kernel

theorem exactSample_52_7 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 52 7 (by decide) 26072766720 21416915520 phases ?_ phasesBound witnessGap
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
