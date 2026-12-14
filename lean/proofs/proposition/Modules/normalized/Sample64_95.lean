import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 775975200 (.node 498841200 (.node 68468400 (.leaf 0) (.leaf 479278800)) (.node 626749200 (.leaf 529074000) (.leaf 698377680))) (.node 1551950400 (.node 1330243200 (.leaf 890089200) (.leaf 1474352880)) (.node 2161645200 (.leaf 1810608800) (.leaf 2238390000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3280258800 (.node 2993047200 (.node 2433740400 (.leaf 2405523120) (.leaf 2793510720)) (.node 3246843600 (.leaf 3103900800) (.leaf 3259095840))) (.node 3850030800 (.node 3724680960 (.leaf 3336693360) (.leaf 3824449200)) (.node 4267863600 (.leaf 4190266080) (.leaf 4526522000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2327925600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 10217006800 (.node 9654044400 (.node 9629146800 (.leaf 9544494960) (.leaf 9644263200)) (.node 9958348400 (.leaf 9699690000) (.leaf 10087677600))) (.node 11088277200 (.node 10309384800 (.leaf 10296594000) (.leaf 10475665200)) (.node 11639628000 (.leaf 11406835440) (.leaf 11972188800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 13226850000 (.node 12380331600 (.node 12138469200 (.leaf 12105213120) (.leaf 12338005680)) (.node 12932920000 (.leaf 12415603200) (.leaf 13191578400))) (.node 13801273200 (.node 13634992800 (.leaf 13269175920) (.leaf 13698946800)) (.node 13967553600 (.leaf 13906292400) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 12087306000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4655851200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 15648833200 (.node 15310587600 (.node 15131516400 (.leaf 14200346160) (.leaf 15297796800)) (.node 15464077200 (.leaf 15390174800) (.leaf 15519504000))) (.node 16166150000 (.node 15907491600 (.leaf 15778162400) (.leaf 15978034800)) (.node 16794320400 (.leaf 16295479200) (.leaf 16824553200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 17769832080 (.node 17185568400 (.node 16960600800 (.leaf 16922228400) (.leaf 17071454400)) (.node 17596378800 (.leaf 17226649440) (.leaf 17692234560))) (.node 18364746400 (.node 18007189200 (.leaf 17847429600) (.leaf 18157819680)) (.node 18457124400 (.leaf 18417999600) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 16838661840 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 20145510000 (.node 19554575040 (.node 18929710800 (.leaf 18623404800) (.leaf 19088989920)) (.node 20020160160 (.leaf 19575738000) (.leaf 20119928400))) (.node 20485745280 (.node 20286208800 (.leaf 20175355200) (.leaf 20422256400)) (.node 20822001200 (.leaf 20563342800) (.leaf 20951330400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 21782732400 (.node 21597976400 (.node 21339318000 (.leaf 21209988800) (.leaf 21416915520)) (.node 21747726000 (.leaf 21727305600) (.leaf 21757150800))) (.node 22326922800 (.node 21936222000 (.leaf 21882500640) (.leaf 22270488240)) (.node 22614134400 (.leaf 22503280800) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 21080659600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 18533869200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 14073368400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 24276938400 (.node 23547862800 (.node 23279256000 (.leaf 23201658480) (.leaf 23445536400)) (.node 24019959600 (.leaf 23977633680) (.leaf 24055231200))) (.node 25607181600 (.node 25108340400 (.leaf 24908803920) (.leaf 25159503600)) (.node 25924626000 (.leaf 25839974160) (.leaf 25939742400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 27003936960 (.node 26383156800 (.node 26253827600 (.leaf 25995169200) (.leaf 26360334000)) (.node 26641815200 (.leaf 26512486000) (.leaf 26771144400))) (.node 27602546400 (.node 27159132000 (.leaf 27029802800) (.leaf 27181954800)) (.node 27702314640 (.leaf 27617662800) (.leaf 27935107200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 25949523600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 29994426000 (.node 29487057600 (.node 28633484880 (.leaf 28433948400) (.leaf 29265350400)) (.node 29564655120 (.leaf 29522329200) (.leaf 29589159600))) (.node 30495825360 (.node 30263032800 (.leaf 30096752400) (.leaf 30368847600)) (.node 31039008000 (.leaf 30928154400) (.leaf 31271800560))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 32332300000 (.node 31814983200 (.node 31606066800 (.leaf 31593276000) (.leaf 31759556400)) (.node 32125373280 (.leaf 31944312400) (.leaf 32202970800))) (.node 32978946000 (.node 32590958400 (.leaf 32461629200) (.leaf 32720287600)) (.node 33120032400 (.leaf 33056543520) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 31426995600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 28382785200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 33987713760 (.node 33396778800 (.node 33256080000 (.leaf 33217707600) (.leaf 33366933600)) (.node 33522128640 (.leaf 33422360400) (.leaf 33966550800))) (.node 34918884000 (.node 34612578000 (.leaf 34453298880) (.leaf 34713478800)) (.node 35085164400 (.leaf 35008419600) (.leaf 35124289200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 36470834400 (.node 35871217200 (.node 35772456720 (.leaf 35535099600) (.leaf 35850054240)) (.node 36315639360 (.leaf 35945910000) (.leaf 36415407600))) (.node 36717735600 (.node 36620060400 (.leaf 36581688000) (.leaf 36703626960)) (.node 36781224480 (.leaf 36747968400) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 35384469120 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 38078211600 (.node 37634797200 (.node 37430593200 (.leaf 37376138800) (.leaf 37564254000)) (.node 37893455600 (.leaf 37764126400) (.leaf 38022784800))) (.node 38410772400 (.node 38231701200 (.leaf 38152114000) (.leaf 38244492000)) (.node 39341942640 (.leaf 38798760000) (.leaf 39468920400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 41126685600 (.node 40273112880 (.node 39843342000 (.leaf 39741015600) (.leaf 39907296000)) (.node 40350710400 (.leaf 40315438800) (.leaf 40609368800))) (.node 41454982800 (.node 41204283120 (.leaf 41161957200) (.leaf 41403819600)) (.node 41902660800 (.leaf 41570100000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 39574735200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 37246809600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 33134141040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 23173441200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 43454611200 (.node 42807965200 (.node 42454011600 (.leaf 42235221600) (.leaf 42678636000)) (.node 43195952800 (.leaf 43066623600) (.leaf 43325282000))) (.node 43888244400 (.node 43583940400 (.leaf 43477434000) (.leaf 43842598800)) (.node 43913142000 (.leaf 43898025600) (.leaf 43997793840))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 45272026800 (.node 44729427600 (.node 44678264400 (.leaf 44299054800) (.leaf 44709865200)) (.node 44928964080 (.leaf 44857335600) (.leaf 45006561600))) (.node 46041195200 (.node 45704939280 (.leaf 45560829600) (.leaf 45782536800)) (.node 46468976400 (.leaf 46392231600) (.leaf 46558512000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 44230586400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 47955267360 (.node 47334487200 (.node 47024097120 (.leaf 46664326800) (.leaf 47223633600)) (.node 47510845200 (.leaf 47489682240) (.leaf 47567279760))) (.node 48498450000 (.node 48080617200 (.leaf 48055035600) (.leaf 48420852480)) (.node 48886437600 (.leaf 48757108400) (.leaf 49015766800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 50295445200 (.node 49717839600 (.node 49415511600 (.leaf 49352022720) (.leaf 49692258000)) (.node 50262030000 (.leaf 49817607840) (.leaf 50283192960))) (.node 51108548400 (.node 50549241600 (.leaf 50438388000) (.leaf 50748778080)) (.node 51214363200 (.leaf 51136765680) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 49274425200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 46636109520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 52652199600 (.node 51990338400 (.node 51473021600 (.leaf 51380643600) (.leaf 51679948320)) (.node 52212045600 (.leaf 52067935920) (.leaf 52241389200))) (.node 52999106160 (.node 52877167200 (.leaf 52766313600) (.leaf 52915539600)) (.node 53043447600 (.leaf 53013214800) (.leaf 53063010000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 54447593200 (.node 53859733200 (.node 53542288800 (.leaf 53473820400) (.leaf 53775081360)) (.node 54188934800 (.leaf 53930276400) (.leaf 54318264000))) (.node 55637421840 (.node 54539971200 (.leaf 54527180400) (.leaf 54706251600)) (.node 56138821200 (.leaf 55870214400) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 53113460400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 57422164800 (.node 56610918000 (.node 56369055600 (.leaf 56317892400) (.leaf 56568592080)) (.node 56801384640 (.leaf 56646189600) (.leaf 57163506400))) (.node 57865579200 (.node 57499762320 (.leaf 57457436400) (.leaf 57699298800)) (.node 58031859600 (.leaf 57929533200) (.leaf 58136878800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 60138078000 (.node 59541174000 (.node 59362102800 (.leaf 58430932560) (.leaf 59528383200)) (.node 59750090400 (.leaf 59620761200) (.leaf 59879419600))) (.node 60954894000 (.node 60293273040 (.leaf 60208621200) (.leaf 60526065600)) (.node 61024906800 (.leaf 61005344400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 58198140000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 56202775200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 51303898800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 62000418480 (.node 61302040800 (.node 61152814800 (.leaf 61069248240) (.leaf 61191187200)) (.node 61826965200 (.leaf 61416154800) (.leaf 61922820960))) (.node 62595332800 (.node 62237775600 (.leaf 62078016000) (.leaf 62388406080)) (.node 62764455600 (.leaf 62687710800) (.leaf 62853991200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 64350514800 (.node 63629966400 (.node 63319576320 (.leaf 62959806000) (.leaf 63519112800)) (.node 63806324400 (.leaf 63785161440) (.leaf 64250746560))) (.node 64793929200 (.node 64652842800 (.leaf 64376096400) (.leaf 64716331680)) (.node 65181916800 (.leaf 65052587600) (.leaf 65311246000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 62931588720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 66113087040 (.node 65957892000 (.node 65647501920 (.leaf 65569904400) (.leaf 65828562800)) (.node 65987737200 (.leaf 65978312400) (.leaf 66013318800))) (.node 66733867200 (.node 66557509200 (.leaf 66501074640) (.leaf 66578672160)) (.node 67404027600 (.leaf 66844720800) (.leaf 67432244880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 68507524800 (.node 68027159200 (.node 67676122800 (.leaf 67599378000) (.leaf 67778449200)) (.node 68250546000 (.leaf 68208220080) (.leaf 68285817600))) (.node 69390090000 (.node 69139390320 (.leaf 68796327600) (.leaf 69338926800)) (.node 69837768000 (.leaf 69769299600) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 67509842400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 65440575200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 70743072400 (.node 70225755600 (.node 70170328800 (.leaf 70155212400) (.leaf 70180110000)) (.node 70590920400 (.leaf 70484414000) (.leaf 70613743200))) (.node 71389718400 (.node 71001730800 (.leaf 70872401600) (.leaf 71260389200)) (.node 71833132800 (.leaf 71700108480) (.leaf 71932901040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 73819746000 (.node 73495936800 (.node 72664534800 (.leaf 72613371600) (.leaf 72864071280)) (.node 73752915600 (.leaf 73717644000) (.leaf 73795241520))) (.node 74493619200 (.node 74225012400 (.leaf 74161058400) (.leaf 74327338800)) (.node 74726411760 (.leaf 74599434000) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 72165693600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 76174898800 (.node 75836653200 (.node 75657582000 (.leaf 75502386960) (.leaf 75823862400)) (.node 75990142800 (.leaf 75916240400) (.leaf 76045569600))) (.node 76637761200 (.node 76433557200 (.leaf 76304228000) (.leaf 76504100400)) (.node 76821544800 (.leaf 76692215600) (.leaf 77287129920))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 78218300160 (.node 77597520000 (.node 77448294000 (.leaf 77364727440) (.leaf 77486666400)) (.node 77752715040 (.leaf 77652946800) (.leaf 78197137200))) (.node 78983190000 (.node 78683885280 (.leaf 78533254800) (.leaf 78944065200)) (.node 79149470400 (.leaf 79059934800) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 77350618800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 75269594400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 70070560560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 61055139600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 42135453360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 64 95 34918884000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (95 * (maximumGapScale / 10) : ℕ) 26771144400 =
      [0, 0, 4655851200, 6983776800, 6983776800, 9311702400, 9311702400, 18623404800, 18623404800, 53542288800, 53542288800, 58198140000, 58198140000, 69837768000, 69837768000, 86133247200, 86133247200, 100100800800, 100100800800, 135019684800, 135019684800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 95 26771144400 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 64 95 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 64 95 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 64 95 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 64 95 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 64 95 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 64 95 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 64 95 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 64 95 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 64 95 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 64 95 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 64 95 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 64 95 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 64 95 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 64 95 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 64 95 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 64 95 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 64 95 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 64 95 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 64 95 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 64 95 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 64 95 20 phases = true := by
  decide +kernel

theorem exactSample_64_95 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 64 95 (by decide) 34918884000 26771144400 phases ?_ phasesBound witnessGap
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
