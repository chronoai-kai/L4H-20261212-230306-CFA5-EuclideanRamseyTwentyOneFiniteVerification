import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 465585120 (.node 299304720 (.node 155195040 (.leaf 0) .empty) (.leaf 349188840)) (.node 698377680 (.leaf 532097280) (.leaf 775975200))) (.node 1163962800 (.node 1015822080 (.leaf 989368380) (.leaf 1064194560)) (.node 1484052570 (.leaf 1396755360) (.leaf 1596291840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2638315680 (.node 2061876960 (.node 1862340480 (.leaf 1829084400) (.leaf 1978736760)) (.node 2560718160 (.leaf 2444321880) (.leaf 2593974240))) (.node 3259095840 (.node 2835836640 (.leaf 2793510720) (.leaf 3126071520)) (.node 3414290880 (.leaf 3358864080) (.leaf 3433690260))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1725403680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4691665440 (.node 4190266080 (.node 4123753920 (.node 3978636480 (.leaf 3724680960) .empty) (.leaf 4162878720)) (.node 4620036960 (.leaf 4423058640) (.leaf 4655851200))) (.node 4834922400 (.node 4763293920 (.leaf 4727479680) (.leaf 4799108160)) (.node 4888643760 (.leaf 4870736640) (.leaf 5276631360))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6475865760 (.node 5878012140 (.node 5703417720 (.leaf 5587021440) (.leaf 5798651040)) (.node 6052606560 (.leaf 5897411520) (.leaf 6185630880))) (.node 6983776800 (.node 6600353760 (.leaf 6518191680) (.leaf 6750984240)) (.node 7138971840 (.leaf 7093326240) (.leaf 7332965640))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5383327950 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3647083440 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8962513560 (.node 8295880320 (.node 7914947040 (.node 7715410560 (.leaf 7618665600) .empty) (.leaf 8147739600)) (.node 8787919140 (.leaf 8380532160) (.leaf 8846117280))) (.node 9282603330 (.node 9156507360 (.leaf 9012397680) (.leaf 9245190240)) (.node 9530801280 (.leaf 9438680160) (.leaf 9777287520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11018847840 (.node 10592061480 (.node 10398067680 (.leaf 10359268920) (.leaf 10542177360)) (.node 10774969920 (.leaf 10708457760) (.leaf 10941250320))) (.node 11307067200 (.node 11232241020 (.leaf 11174042880) (.leaf 11258694720)) (.node 11639628000 (.leaf 11406835440) (.leaf 11726925210))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10242872640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12881188320 (.node 12648395760 (.node 12071957040 (.leaf 11968276320) (.leaf 12221609400)) (.node 12803590800 (.leaf 12687194520) (.leaf 12836846880))) (.node 13501968480 (.node 13078709280 (.leaf 13036383360) (.leaf 13368944160)) (.node 13657163520 (.leaf 13601736720) (.leaf 13676562900))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14970352320 (.node 14827095360 (.node 14433138720 (.leaf 14405751360) (.leaf 14665931280)) (.node 14898723840 (.leaf 14862909600) (.leaf 14934538080))) (.node 15131516400 (.node 15041980800 (.leaf 15006166560) (.leaf 15077795040)) (.node 15626200590 (.leaf 15519504000) (.leaf 15829894080))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13967553600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11839164480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7449361920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17226649440 (.node 16428503520 (.node 16140284160 (.node 16120884780 (.leaf 16041523680) .empty) (.leaf 16295479200)) (.node 16761064320 (.leaf 16718738400) (.leaf 16993856880))) (.node 17692234560 (.node 17381844480 (.leaf 17336198880) (.leaf 17575838280)) (.node 17958283200 (.leaf 17861538240) (.leaf 18070522470))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19205386200 (.node 18565206660 (.node 18490380480 (.leaf 18390612240) (.leaf 18538752960)) (.node 18856197360 (.leaf 18623404800) (.leaf 19088989920))) (.node 19681552800 (.node 19399380000 (.leaf 19255270320) (.leaf 19488062880)) (.node 20020160160 (.leaf 19773673920) (.leaf 20358767520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18157819680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21416915520 (.node 20834934120 (.node 20640940320 (.leaf 20552257440) (.leaf 20785050000)) (.node 21017842560 (.leaf 20951330400) (.leaf 21184122960))) (.node 21649708080 (.node 21501567360 (.leaf 21475113660) (.leaf 21549939840)) (.node 21969797850 (.leaf 21882500640) (.leaf 22082037120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23279256000 (.node 22704121440 (.node 22348085760 (.leaf 22314829680) (.leaf 22464482040)) (.node 23046463440 (.leaf 22891268400) (.leaf 23079719520))) (.node 23744841120 (.node 23611816800 (.leaf 23321581920) (.leaf 23628444840)) (.node 23919435540 (.leaf 23900036160) (.leaf 24210426240))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22211148960 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20485745280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25374389040 (.node 25177410720 (.node 25105782240 (.node 25069968000 (.leaf 25034153760) .empty) (.leaf 25141596480)) (.node 25249039200 (.leaf 25213224960) (.leaf 25284853440))) (.node 26363757420 (.node 25869073230 (.leaf 25762376640) (.leaf 26072766720)) (.node 26538351840 (.leaf 26383156800) (.leaf 26671376160))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27935107200 (.node 27469522080 (.node 27236729520 (.leaf 27003936960) (.leaf 27391924560)) (.node 27624717120 (.leaf 27579071520) (.leaf 27818710920))) (.node 28313395110 (.node 28104410880 (.leaf 27968363280) (.leaf 28201155840)) (.node 28633484880 (.leaf 28400692320) (.leaf 28733253120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26961611040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29730935520 (.node 29331862560 (.node 28866277440 (.leaf 28808079300) (.leaf 29099070000)) (.node 29498142960 (.leaf 29448258840) (.leaf 29642252640))) (.node 60991650720 (.node 30016546560 (.leaf 29924425440) (.leaf 30263032800)) (.node 61330258080 (.leaf 61238136960) (.leaf 61486334910))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 62853991200 (.node 61922820960 (.node 61731109440 (.leaf 61612430880) (.leaf 61806424680)) (.node 62388406080 (.leaf 61981019100) (.leaf 62621198640))) (.node 63435972600 (.node 63150272640 (.leaf 63053527680) (.leaf 63319576320)) (.node 63785161440 (.leaf 63629966400) (.leaf 64017954000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 61523748000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28781625600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24908803920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15946290360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 65385610290 (.node 64871526720 (.node 64583307360 (.node 64293072480 (.leaf 64250746560) .empty) (.leaf 64716331680)) (.node 64970287200 (.leaf 64890926100) (.leaf 65065520520))) (.node 65898201600 (.node 65862387360 (.leaf 65647501920) (.leaf 65880294480)) (.node 65969830080 (.leaf 65934015840) (.leaf 66005644320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 67044257280 (.node 66606059520 (.node 66113087040 (.leaf 66077272800) (.leaf 66578672160)) (.node 66695068440 (.leaf 66645184320) (.leaf 66790301760))) (.node 67509842400 (.node 67335247980 (.leaf 67121854800) (.leaf 67410074160)) (.node 67829932170 (.leaf 67642866720) (.leaf 67933101600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 66041458560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 68906597760 (.node 68324616360 (.node 68174964000 (.leaf 68130622560) (.leaf 68208220080)) (.node 68707061280 (.leaf 68610316320) (.leaf 68790201480))) (.node 69372182880 (.node 69043534560 (.leaf 68939853840) (.leaf 69139390320)) (.node 69604975440 (.leaf 69536507040) (.leaf 69704743680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 70613743200 (.node 70070560560 (.node 69837768000 (.leaf 69779569860) (.leaf 69992963040)) (.node 70303353120 (.leaf 70236840960) (.leaf 70469633520))) (.node 71622510960 (.node 71234523360 (.leaf 70768938240) (.leaf 71573130720)) (.node 71766620640 (.leaf 71729207550) (.leaf 71855303520))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 69753116160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 67975427520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 73393145280 (.node 72631278720 (.node 72165693600 (.node 72049297320 (.leaf 71973982080) .empty) (.leaf 72223891740)) (.node 73096863840 (.leaf 72864071280) (.leaf 73296400320))) (.node 74028034080 (.node 73678845240 (.leaf 73562448960) (.leaf 73872839040)) (.node 74411457120 (.leaf 74260826640) (.leaf 74493619200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 75890374560 (.node 75308393160 (.node 75133798740 (.leaf 75114399360) (.leaf 75213159840)) (.node 75424789440 (.leaf 75358277280) (.leaf 75628482930))) (.node 76141074240 (.node 76105260000 (.leaf 76069445760) (.leaf 76123167120)) (.node 76212702720 (.leaf 76176888480) (.leaf 76248516960))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 74826180000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 77033174400 (.node 76821544800 (.node 76355959680 (.leaf 76320145440) (.leaf 76705148520)) (.node 76888056960 (.leaf 76848932160) (.leaf 76937941080))) (.node 77364727440 (.node 77287129920 (.leaf 77131934880) (.leaf 77341904640)) (.node 77578120620 (.leaf 77420154240) (.leaf 77652946800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 78853188960 (.node 78218300160 (.node 78072804810 (.leaf 77885739360) (.leaf 78175974240)) (.node 78417836640 (.leaf 78373495200) (.leaf 78567489000))) (.node 79149470400 (.node 78994275360 (.leaf 78949933920) (.leaf 79033074120)) (.node 79382262960 (.leaf 79182726480) (.leaf 79615055520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 77752715040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 76284331200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 71932901040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80673203520 (.node 80080640640 (.node 79995988800 (.node 79947616320 (.leaf 79847848080) .empty) (.leaf 80022442500)) (.node 80479713600 (.leaf 80313433200) (.leaf 80546225760))) (.node 81816003360 (.node 81011810880 (.leaf 80856615840) (.leaf 81477396000)) (.node 81972080190 (.leaf 81865383600) (.leaf 82009493280))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 83539272960 (.node 82466764380 (.node 82292169960 (.leaf 82216854720) (.leaf 82408566240)) (.node 83106943920 (.leaf 82874151360) (.leaf 83339736480))) (.node 84270906720 (.node 83921717880 (.leaf 83636017920) (.leaf 84115711680)) (.node 84503699280 (.leaf 84416402070) (.leaf 84654329760))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 82175773680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 85551265800 (.node 85147302240 (.node 84911086260 (.leaf 84836260080) (.leaf 85069052640)) (.node 85357272000 (.leaf 85202076960) (.leaf 85456032480))) (.node 86276504160 (.node 85667662080 (.leaf 85601149920) (.leaf 86133247200)) (.node 86348132640 (.leaf 86312318400) (.leaf 86366039760))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 87180813720 (.node 86527203840 (.node 86455575360 (.leaf 86419761120) (.leaf 86491389600)) (.node 87064417440 (.leaf 86598832320) (.leaf 87130929600))) (.node 87584777280 (.node 87374807520 (.leaf 87276047040) (.leaf 87530002560)) (.node 87820993260 (.leaf 87663026880) (.leaf 87895819440))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 86383946880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 84736491840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 89237148000 (.node 88660709280 (.node 88461172800 (.node 88418846880 (.leaf 88315677450) .empty) (.leaf 88616367840)) (.node 89096061600 (.leaf 88810361640) (.leaf 89192806560))) (.node 89857928160 (.node 89425599120 (.leaf 89392343040) (.leaf 89625135600)) (.node 90022252320 (.leaf 89974324440) (.leaf 90238861440))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 91875463680 (.node 90916076160 (.node 90556305840 (.leaf 90323513280) (.leaf 90722586240)) (.node 91254683520 (.leaf 91099488480) (.leaf 91720268640))) (.node 92252365920 (.node 92108256240 (.leaf 92058876000) (.leaf 92214952830)) (.node 92459727360 (.leaf 92418646320) (.leaf 92651438880))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 90265315140 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 93878890560 (.node 93349816560 (.node 92952699840 (.leaf 92736090720) (.leaf 93117024000)) (.node 93737804160 (.leaf 93582609120) (.leaf 93782145600))) (.node 94513779360 (.node 94314242880 (.leaf 94164590520) (.leaf 94358584320)) (.node 94746571920 (.leaf 94659274710) (.leaf 94979364480))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 95844022560 (.node 95444949600 (.node 95311925280 (.leaf 95153958900) (.leaf 95390174880)) (.node 95698905120 (.leaf 95600144640) (.leaf 95794138440))) (.node 96519376800 (.node 96376119840 (.leaf 95910534720) (.leaf 96483562560)) (.node 96591005280 (.leaf 96555191040) (.leaf 96608912400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 95079132720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 92709637020 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 87995587680 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 79779379680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 64168584480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 22 32125373280) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (22 * (maximumGapScale / 10) : ℕ) 30263032800 =
      [0, 0, 32125373280, 32125373280, 51679948320, 51679948320, 62388406080, 62388406080, 67975427520, 67975427520, 93582609120, 93582609120, 97307290080, 97307290080, 108946918080, 108946918080, 114068354400, 118724205600, 118724205600, 128501493120, 128501493120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 22 30263032800 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 22 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 22 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 22 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 22 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 22 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 22 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 22 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 22 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 22 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 22 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 22 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 22 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 22 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 22 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 22 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 22 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 22 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 22 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 22 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 22 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 22 20 phases = true := by
  decide +kernel

theorem exactSample_57_22 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((22 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 22 (by decide) 32125373280 30263032800 phases ?_ phasesBound witnessGap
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
