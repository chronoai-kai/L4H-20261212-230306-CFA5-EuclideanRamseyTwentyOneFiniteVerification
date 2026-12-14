import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 581981400 (.node 423259200 (.leaf 0) (.leaf 465585120)) (.node 1058148000 (.leaf 895356000) .empty)) (.node 2095133040 (.node 2082880800 (.leaf 1396755360) .empty) (.node 2793510720 (.leaf 2327925600) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3782879100 (.node 3560356800 (.node 3491888400 (.leaf 2875672800) .empty) (.node 3724680960 (.leaf 3581424000) .empty)) (.node 4073869800 (.node 3928374450 (.leaf 3809332800) .empty) (.node 4444221600 (.leaf 4190266080) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2865139200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5551207200 (.node 5121436320 (.node 4834922400 (.leaf 4772247480) (.leaf 5079110400)) (.node 5237832600 (.leaf 5145940800) .empty)) (.node 6518191680 (.node 6052606560 (.leaf 5819814000) .empty) (.node 6846840000 (.leaf 6750984240) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8380532160 (.node 7531524000 (.node 7520990400 (.leaf 7449361920) .empty) (.node 8293234950 (.leaf 8147739600) .empty)) (.node 8584225650 (.node 8465184000 (.leaf 8438730300) .empty) (.node 9100072800 (.leaf 8729721000) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6983776800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4655851200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10242872640 (.node 9801792000 (.node 9734961600 (.leaf 9490773600) (.leaf 9777287520)) (.node 10207058400 (.leaf 9893683800) .empty)) (.node 11406835440 (.node 11174042880 (.leaf 10475665200) .empty) (.node 11639628000 (.leaf 11502691200) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12949086150 (.node 12486146400 (.node 12187375200 (.leaf 12176841600) .empty) (.node 12864852000 (.leaf 12803590800) .empty)) (.node 13121035200 (.node 13094581500 (.leaf 13036383360) .empty) (.node 13755924000 (.leaf 13385572200) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 12105213120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15131516400 (.node 14549535000 (.node 14390812800 (.leaf 14146624800) (.leaf 14433138720)) (.node 14898723840 (.leaf 14862909600) .empty)) (.node 16062686640 (.node 15829894080 (.leaf 15473858400) .empty) (.node 16158542400 (.leaf 16116408000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17520703200 (.node 17141997600 (.node 16832692800 (.leaf 16761064320) .empty) (.node 17459442000 (.leaf 17168451300) .empty)) (.node 17750432700 (.node 17692234560 (.leaf 17604937350) .empty) (.node 18041423400 (.leaf 17776886400) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16295479200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13967553600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9311702400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19554575040 (.node 19088989920 (.node 18623404800 (.leaf 18411775200) (.leaf 18802476000)) (.node 19438178760 (.leaf 19205386200) .empty)) (.node 20129709600 (.node 20020160160 (.leaf 19787367600) .empty) (.node 20485745280 (.leaf 20369349000) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21488544000 (.node 20814393600 (.node 20772259200 (.leaf 20718537840) .empty) (.node 21416915520 (.leaf 20951330400) .empty)) (.node 22115293200 (.node 21824302500 (.leaf 21797848800) .empty) (.node 22406283900 (.leaf 22260788550) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20583763200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23861237400 (.node 23279256000 (.node 22813670880 (.leaf 22697274600) (.leaf 23067626400)) (.node 23744841120 (.leaf 23458327200) .empty)) (.node 24676011360 (.node 24210426240 (.leaf 24100876800) .empty) (.node 25025200200 (.leaf 24785560800) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26144395200 (.node 25607181600 (.node 25428110400 (.leaf 25239614400) .empty) (.node 26072766720 (.leaf 25818811200) .empty)) (.node 26480153700 (.node 26453700000 (.leaf 26189163000) .empty) (.node 26771144400 (.leaf 26625649050) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25141596480 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22432737600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 54473459040 (.node 54269765550 (.node 54007873920 (.leaf 53833279500) (.leaf 54124270200)) (.node 54415260900 (.leaf 54388807200) .empty)) (.node 54706251600 (.node 54637783200 (.leaf 54616716000) .empty) (.node 55333000800 (.leaf 55322467200) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 57139992000 (.node 56115259200 (.node 56103006960 (.leaf 55870214400) .empty) (.node 57034177200 (.leaf 56801384640) .empty)) (.node 57732554880 (.node 57616158600 (.leaf 57302784000) .empty) (.node 58198140000 (.leaf 57774880800) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 55404629280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 59071112100 (.node 58663725120 (.node 58608950400 (.leaf 58489130700) .empty) (.node 58925616750 (.leaf 58780121400) .empty)) (.node 59272567200 (.node 59178319200 (.leaf 59129310240) .empty) (.node 59362102800 (.leaf 59293634400) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 61690028400 (.node 60758858160 (.node 60526065600 (.leaf 60060480480) .empty) (.node 61457235840 (.leaf 61242350400) .empty)) (.node 62155613520 (.node 61958635200 (.leaf 61795843200) .empty) (.node 62430732000 (.leaf 62388406080) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 59988852000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 58409769600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 53753918400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18157819680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 63581467950 (.node 63290477250 (.node 63144981900 (.leaf 63065620800) (.leaf 63264801600)) (.node 63435972600 (.leaf 63319576320) .empty)) (.node 63834170400 (.node 63785161440 (.leaf 63726963300) .empty) (.node 63949485600 (.leaf 63928418400) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 66113087040 (.node 65414709360 (.node 65181916800 (.leaf 64716331680) .empty) (.node 65898201600 (.leaf 65816805600) .empty)) (.node 66614486400 (.node 66451694400 (.leaf 66345879600) .empty) (.node 66897230400 (.leaf 66811464720) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 64017954000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 67946328450 (.node 67721472000 (.node 67235968800 (.leaf 67086583200) (.leaf 67509842400)) (.node 67920652800 (.leaf 67800833100) .empty)) (.node 68382814500 (.node 68091823800 (.leaf 67975427520) .empty) (.node 68584269600 (.leaf 68441012640) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 70554052800 (.node 69837768000 (.node 69255786600 (.leaf 68906597760) .empty) (.node 70472656800 (.leaf 70070560560) .empty)) (.node 71107545600 (.node 71001730800 (.leaf 70768938240) .empty) (.node 71467315920 (.leaf 71270337600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 68673805200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 67044257280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 72576504000 (.node 72165693600 (.node 71742434400 (.leaf 71700108480) (.leaf 71891820000)) (.node 72523836000 (.leaf 72456684300) .empty)) (.node 72747675000 (.node 72631278720 (.leaf 72602179650) .empty) (.node 73096863840 (.leaf 73038665700) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 74726411760 (.node 73911637800 (.node 73562448960 (.leaf 73329656400) .empty) (.node 74616141600 (.leaf 74493619200) .empty)) (.node 75424789440 (.node 75209904000 (.leaf 75128508000) .empty) (.node 75763396800 (.leaf 75657582000) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 73240120800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 77112535500 (.node 76398285600 (.node 76355959680 (.leaf 76123167120) .empty) (.node 76821544800 (.leaf 76547671200) .empty)) (.node 77403526200 (.node 77258030850 (.leaf 77179687200) .empty) (.node 77895972000 (.leaf 77752715040) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 79271992800 (.node 78567489000 (.node 78218300160 (.leaf 78101903880) .empty) (.node 79149470400 (.leaf 78683885280) .empty)) (.node 79865755200 (.node 79784359200 (.leaf 79382262960) .empty) (.node 80313433200 (.leaf 80080640640) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 77985507600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 75862987200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 71553081600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 81768386700 (.node 81203522400 (.node 80779018320 (.leaf 80518838400) (.leaf 81054136800)) (.node 81622891350 (.leaf 81477396000) .empty)) (.node 82059377400 (.node 81913882050 (.leaf 81835538400) .empty) (.node 82408566240 (.leaf 82335052800) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 84440210400 (.node 83223340200 (.node 82874151360 (.leaf 82641358800) .empty) (.node 83805321600 (.leaf 83339736480) .empty)) (.node 84736491840 (.node 84521606400 (.leaf 84490005600) .empty) (.node 85075099200 (.leaf 84969284400) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 82551823200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 86990904000 (.node 86424237900 (.node 86133247200 (.leaf 85434869520) (.leaf 86278742550)) (.node 86715228600 (.leaf 86491389600) .empty)) (.node 87530002560 (.node 87297210000 (.leaf 87064417440) .empty) (.node 87995587680 (.leaf 87879191400) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 89730950400 (.node 89177457600 (.node 89145856800 (.leaf 89096061600) .empty) (.node 89625135600 (.leaf 89392343040) .empty)) (.node 90090720720 (.node 90053964000 (.leaf 89830540800) .empty) (.node 90789098400 (.leaf 90498107700) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 88461172800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 85174689600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 92185853760 (.node 91487476080 (.node 91147240800 (.leaf 91080089100) (.leaf 91371079800)) (.node 91953061200 (.leaf 91720268640) .empty)) (.node 92651438880 (.node 92535042600 (.leaf 92482135200) .empty) (.node 93117024000 (.leaf 92767835160) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 94386801600 (.node 93833308800 (.node 93801708000 (.leaf 93751912800) .empty) (.node 94280986800 (.leaf 94048194240) .empty)) (.node 94746571920 (.node 94709815200 (.leaf 94513779360) .empty) (.node 95153958900 (.leaf 95086807200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 93699005400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 96376119840 (.node 95803092000 (.node 95735940300 (.leaf 95590444950) .empty) (.node 96143327280 (.leaf 96026931000) .empty)) (.node 97190893800 (.node 97137986400 (.leaf 96608912400) .empty) (.node 97772875200 (.leaf 97307290080) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 99402423120 (.node 98457559200 (.node 98407764000 (.leaf 98354856600) .empty) (.node 99169630560 (.leaf 98936838000) .empty)) (.node 99809810100 (.node 99742658400 (.leaf 99518819400) .empty) (.node 100100800800 (.leaf 99955305450) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 98238460320 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 95444949600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90934593750 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 80419248000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 62853991200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 63 10 34918884000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 26771144400 =
      [0, 0, 2327925600, 2327925600, 10475665200, 10475665200, 45394549200, 45394549200, 48886437600, 48886437600, 76821544800, 76821544800, 83805321600, 83805321600, 86133247200, 101264763600, 101264763600, 117560242800, 117560242800, 138511573200, 138511573200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 10 26771144400 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 63 10 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 63 10 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 63 10 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 63 10 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 63 10 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 63 10 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 63 10 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 63 10 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 63 10 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 63 10 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 63 10 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 63 10 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 63 10 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 63 10 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 63 10 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 63 10 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 63 10 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 63 10 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 63 10 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 63 10 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 63 10 20 phases = true := by
  decide +kernel

theorem exactSample_63_10 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 63 10 (by decide) 34918884000 26771144400 phases ?_ phasesBound witnessGap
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
