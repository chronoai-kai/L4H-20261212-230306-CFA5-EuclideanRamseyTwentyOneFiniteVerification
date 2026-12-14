import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 831402000 (.node 332560800 (.node 89535600 (.leaf 0) (.leaf 205405200)) (.node 698377680 (.leaf 581981400) .empty)) (.node 1396755360 (.node 1163962800 (.leaf 890089200) (.leaf 1343034000)) (.node 1574773200 (.leaf 1454953500) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 1862340480 (.node 1745944200 (.leaf 1662804000) (.leaf 1829084400)) (.node 2327925600 (.leaf 2222110800) .empty)) (.node 2856999600 (.node 2618916300 (.leaf 2596532400) (.leaf 2660486400)) (.node 3491888400 (.leaf 2909907000) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1587222000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 3850030800 (.node 3724680960 (.leaf 3658168800) (.leaf 3782879100)) (.node 4190266080 (.leaf 3957473520) .empty)) (.node 4973295600 (.node 4655851200 (.leaf 4489570800) (.leaf 4946841900)) (.node 5103529200 (.leaf 4988412000) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6357027600 (.node 5986094400 (.node 5608184400 (.leaf 5487253200) (.leaf 5819814000)) (.node 6243073200 (.leaf 6110804700) .empty)) (.node 6518191680 (.node 6484935600 (.leaf 6432426000) .empty) (.node 6915308400 (.leaf 6877962000) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5354228880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3614410800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8284676400 (.node 7599992400 (.node 7252383600 (.leaf 7216569360) (.leaf 7482618000)) (.node 8147739600 (.leaf 7682154480) .empty)) (.node 8846117280 (.node 8505882000 (.leaf 8314020000) (.leaf 8613324720)) (.node 8994258000 (.leaf 8969360400) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10264035600 (.node 9759380400 (.node 9544494960 (.leaf 9311702400) (.leaf 9629146800)) (.node 10230620400 (.leaf 10143104400) .empty)) (.node 11012878800 (.node 10641945600 (.leaf 10475665200) (.leaf 10941250320)) (.node 11174042880 (.leaf 11140786800) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9078909840 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 23944377600 (.node 23744841120 (.node 23463039600 (.leaf 23445536400) (.leaf 23512048560)) (.node 23861237400 (.leaf 23758534800) .empty)) (.node 24676011360 (.node 24210426240 (.leaf 23977633680) (.leaf 24443218800)) (.node 25025200200 (.leaf 24908803920) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 26272303200 (.node 25712996400 (.node 25607181600 (.leaf 25440901200) (.leaf 25696717200)) (.node 26189163000 (.leaf 25839974160) .empty)) (.node 26592073200 (.node 26538351840 (.leaf 26281054800) .empty) (.node 27003936960 (.leaf 26771144400) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 25078107600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11639628000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6983776800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 28464181200 (.node 27845571600 (.node 27702314640 (.leaf 27353125800) (.leaf 27829292400)) (.node 28101387600 (.leaf 27935107200) .empty)) (.node 28866277440 (.node 28600228800 (.leaf 28517088600) (.leaf 28633484880)) (.node 29331862560 (.leaf 29099070000) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 30263032800 (.node 29783754000 (.node 29681051400 (.leaf 29597911200) (.leaf 29733958800)) (.node 30096752400 (.leaf 30079249200) .empty)) (.node 30595593600 (.node 30468438000 (.leaf 30352568400) (.leaf 30495825360)) (.node 30961410480 (.leaf 30845014200) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 29564655120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 32008977000 (.node 31659788160 (.node 31426995600 (.leaf 31153122000) (.leaf 31606066800)) (.node 31925836800 (.leaf 31850254800) .empty)) (.node 32590958400 (.node 32358165840 (.leaf 32125373280) (.leaf 32485143600)) (.node 32859565200 (.leaf 32823750960) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 34045911900 (.node 33172939800 (.node 32923519200 (.leaf 32897264400) (.leaf 33120032400)) (.node 33987713760 (.leaf 33754921200) .empty)) (.node 34336902600 (.node 34220506320 (.leaf 34113063600) .empty) (.node 34686091440 (.leaf 34453298880) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 32881949100 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 31094434800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 36082846800 (.node 35366562000 (.node 35209874700 (.leaf 34918884000) (.leaf 35251444800)) (.node 35871217200 (.leaf 35750286000) .empty)) (.node 36373837500 (.node 36261918000 (.leaf 36249127200) (.leaf 36315639360)) (.node 36506106000 (.leaf 36493657200) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 37515416400 (.node 37178341200 (.node 36781224480 (.leaf 36747968400) (.leaf 37140994800)) (.node 37479602160 (.leaf 37246809600) .empty)) (.node 37745650800 (.node 37579370400 (.leaf 37537800300) .empty) (.node 38410772400 (.leaf 37863025200) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 36695458800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 39408454800 (.node 39109150080 (.node 38768914800 (.leaf 38577052800) (.leaf 38876357520)) (.node 39341942640 (.leaf 39257290800) .empty)) (.node 39892179600 (.node 39574735200 (.leaf 39513474000) (.leaf 39807527760)) (.node 40406137200 (.leaf 40022413200) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 41437075680 (.node 41204283120 (.node 40904978400 (.leaf 40738698000) (.leaf 41161957200)) (.node 41403819600 (.leaf 41275911600) .empty)) (.node 42529410000 (.node 42401502000 (.leaf 41902660800) .empty) (.node 43066623600 (.leaf 42601038480) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 40527068400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 38547709200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 34752603600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 27269985600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 44230586400 (.node 43888244400 (.node 43399184400 (.leaf 43311668400) (.leaf 43782908400)) (.node 43997793840 (.leaf 43913142000) .empty)) (.node 44696171520 (.node 44548030800 (.leaf 44463378960) (.leaf 44572928400)) (.node 45036406800 (.leaf 44928964080) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 46129683600 (.node 45931762800 (.node 45394549200 (.leaf 45257612400) (.leaf 45860134320)) (.node 46059670800 (.leaf 45942296400) .empty)) (.node 47185261200 (.node 47024097120 (.leaf 46558512000) (.leaf 47057353200)) (.node 47556194400 (.leaf 47299215600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 45228268800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 48653645040 (.node 48553876800 (.node 48055035600 (.leaf 47934104400) (.leaf 48438759600)) (.node 48595446900 (.leaf 48568993200) .empty)) (.node 49352022720 (.node 49052718000 (.leaf 48886437600) (.leaf 49119230160)) (.node 49692258000 (.leaf 49584815280) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 50923372500 (.node 50050400400 (.node 49884120000 (.leaf 49817607840) (.leaf 49927878000)) (.node 50881802400 (.leaf 50685289200) .empty)) (.node 51214363200 (.node 50981570640 (.leaf 50945756400) .empty) (.node 51320178000 (.leaf 51282831600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 49759409700 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 47722474800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 52199254800 (.node 51967515600 (.node 51796344600 (.leaf 51713204400) (.leaf 51955066800)) (.node 52145533440 (.leaf 52087335300) .empty)) (.node 52710886800 (.node 52589955600 (.leaf 52378326000) (.leaf 52652199600)) (.node 52843911120 (.leaf 52745893200) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 53775081360 (.node 53452753200 (.node 53251298100 (.leaf 53209728000) (.leaf 53336883600)) (.node 53708569200 (.leaf 53542288800) .empty)) (.node 54240666480 (.node 54124270200 (.leaf 54007873920) (.leaf 54207410400)) (.node 54706251600 (.leaf 54473459040) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 52960307400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 55976029200 (.node 55637421840 (.node 55537653600 (.leaf 55341140400) (.leaf 55601607600)) (.node 55870214400 (.leaf 55703934000) .empty)) (.node 56544087600 (.node 56452195800 (.leaf 56103006960) (.leaf 56535336000)) (.node 56855106000 (.leaf 56801384640) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 58108604400 (.node 57533018400 (.node 57366738000 (.leaf 57266969760) (.leaf 57499762320)) (.node 57965347440 (.leaf 57616158600) .empty)) (.node 58677418800 (.node 58364420400 (.leaf 58198140000) .empty) (.node 58780121400 (.leaf 58727214000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 57034177200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 55288233000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 51679948320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 59944084200 (.node 59594895360 (.node 59129310240 (.leaf 58896517680) (.leaf 59362102800)) (.node 59860944000 (.leaf 59827687920) .empty)) (.node 60526065600 (.node 60046786800 (.leaf 59996991600) (.leaf 60359785200)) (.node 60731470800 (.leaf 60615601200) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 62113287600 (.node 61690028400 (.node 61357467600 (.leaf 61224443280) (.leaf 61457235840)) (.node 61922820960 (.leaf 61869099600) .empty)) (.node 62621198640 (.node 62272009800 (.leaf 62188869600) (.leaf 62388406080)) (.node 62853991200 (.leaf 62748176400) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 61108047000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 64308944700 (.node 63435972600 (.node 63186552000 (.leaf 63160297200) (.leaf 63383065200)) (.node 64250746560 (.leaf 64017954000) .empty)) (.node 64599935400 (.node 64483539120 (.leaf 64376096400) (.leaf 64516795200)) (.node 64949124240 (.leaf 64716331680) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 65978312400 (.node 65514477600 (.node 65271452400 (.leaf 65181916800) (.leaf 65472907500)) (.node 65880294480 (.leaf 65763898200) .empty)) (.node 66134250000 (.node 66072006000 (.leaf 66013318800) .empty) (.node 66512160000 (.leaf 66345879600) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 65015636400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 63122598000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 67404027600 (.node 66769138800 (.node 66636870300 (.leaf 66578672160) (.leaf 66756690000)) (.node 67044257280 (.leaf 67011001200) .empty)) (.node 67778449200 (.node 67509842400 (.leaf 67441374000) (.leaf 67742634960)) (.node 67842403200 (.leaf 67800833100) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 69372182880 (.node 68964795900 (.node 68673805200 (.leaf 68208220080) (.leaf 68840085600)) (.node 69139390320 (.leaf 69031947600) .empty)) (.node 69776506800 (.node 69671487600 (.leaf 69604975440) .empty) (.node 70070560560 (.leaf 69837768000) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 68126058000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 71538944400 (.node 71001730800 (.node 70669170000 (.leaf 70285446000) (.leaf 70790101200)) (.node 71424990000 (.leaf 71168011200) .empty)) (.node 72594522000 (.node 71700108480 (.leaf 71666852400) (.leaf 72165693600)) (.node 72792442800 (.leaf 72664534800) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 74028034080 (.node 73541286000 (.node 73466593200 (.leaf 73329656400) (.leaf 73495936800)) (.node 73795241520 (.leaf 73662217200) .empty)) (.node 74176174800 (.node 74151277200 (.leaf 74045941200) .empty) (.node 74493619200 (.leaf 74260826640) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 72864071280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 70155212400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 66524950800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 58863261600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 43278253200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 54 65 28433948400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (54 * maximumGapScale : ℕ) 21
      (65 * (maximumGapScale / 10) : ℕ) 4988412000 =
      [0, 7316337600, 17792002800, 23944377600, 35916566400, 40406137200, 53874849600, 55205092800, 67676122800, 69172646400, 71168011200, 99601959600, 99601959600, 100267081200, 103592689200, 105588054000, 107084577600, 112239270000, 115066036800, 123047496000, 125541702000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 54 65 4988412000 = 28433948400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 54 65 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 54 65 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 54 65 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 54 65 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 54 65 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 54 65 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 54 65 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 54 65 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 54 65 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 54 65 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 54 65 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 54 65 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 54 65 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 54 65 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 54 65 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 54 65 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 54 65 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 54 65 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 54 65 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 54 65 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 54 65 20 phases = true := by
  decide +kernel

theorem exactSample_54_65 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((28433948400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 54 65 (by decide) 28433948400 4988412000 phases ?_ phasesBound witnessGap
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
