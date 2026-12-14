import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1592791200 (.node 831402000 (.node 698377680 (.node 273873600 (.leaf 211629600) .empty) (.leaf 775975200)) (.node 1095494400 (.leaf 846518400) (.leaf 1481407200))) (.node 2327925600 (.node 1862340480 (.node 1810608800 (.leaf 1707145440) .empty) (.leaf 1995364800)) (.node 2521919400 (.leaf 2473420950) (.leaf 2618916300))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 4288284000 (.node 3259095840 (.node 2845242400 (.node 2793510720 (.leaf 2715913200) .empty) (.leaf 2993047200)) (.node 3724680960 (.leaf 3325608000) (.leaf 3879876000))) (.node 4914509600 (.node 4489570800 (.leaf 4397192800) (.leaf 4888643760)) (.node 5154692400 (.leaf 5079110400) (.leaf 5237832600))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2660486400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6348888000 (.node 5819814000 (.node 5625820200 (.node 5528823300 (.leaf 5431826400) .empty) (.leaf 5713999200)) (.node 6052606560 (.leaf 5949143200) (.leaf 6318655200))) (.node 6651216000 (.node 6518191680 (.leaf 6466460000) (.leaf 6625634400)) (.node 6983776800 (.leaf 6804705600) (.leaf 7162848000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8018410400 (.node 7700061600 (.node 7618665600 (.node 7520990400 (.leaf 7449361920) .empty) (.leaf 7648898400)) (.node 7805397600 (.leaf 7798550760) (.leaf 7879132800))) (.node 8341733400 (.node 8147739600 (.leaf 8070142080) (.leaf 8293234950)) (.node 8535727200 (.leaf 8438730300) (.leaf 8627018400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7341919200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 5383327950 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10242872640 (.node 9156507360 (.node 9066657600 (.node 9053044000 (.leaf 8812861200) .empty) (.leaf 9078909840)) (.node 9976824000 (.leaf 9448639200) (.leaf 10087677600))) (.node 11122311200 (.node 10974506400 (.node 10708457760 (.leaf 10641945600) .empty) (.leaf 11057646600)) (.node 11251640400 (.leaf 11174042880) (.leaf 11307067200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12471030000 (.node 12260408160 (.node 11762150400 (.node 11639628000 (.leaf 11445634200) .empty) (.leaf 11851257600)) (.node 12338005680 (.leaf 12286274000) (.leaf 12415603200))) (.node 13191578400 (.node 13121035200 (.leaf 12486146400) (.leaf 13136151600)) (.node 13320907600 (.leaf 13269175920) (.leaf 13346773440))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11348637300 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14549535000 (.node 14355541200 (.node 14258544300 (.node 14161547400 (.leaf 13967553600) .empty) (.leaf 14300114400)) (.node 14404039650 (.leaf 14390812800) (.leaf 14433138720))) (.node 15297796800 (.node 14898723840 (.leaf 14632675200) (.leaf 14965236000)) (.node 15364308960 (.leaf 15336921600) (.leaf 15519504000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17071454400 (.node 16554137600 (.node 16528271760 (.node 16450674240 (.leaf 16158542400) .empty) (.leaf 16540524000)) (.node 16877460600 (.leaf 16794320400) (.leaf 16980163200))) (.node 17459442000 (.node 17265448200 (.leaf 17168451300) (.leaf 17313946650)) (.node 17548977600 (.leaf 17537039520) (.leaf 17588771200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15630357600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13755924000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8729721000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18955965600 (.node 18265262400 (.node 17988516000 (.node 17907120000 (.leaf 17801784000) .empty) (.leaf 18086191200)) (.node 18623404800 (.leaf 18444333600) (.leaf 18802476000))) (.node 19554575040 (.node 19258293600 (.node 19236016800 (.leaf 19088989920) .empty) (.leaf 19288526400)) (.node 19787367600 (.leaf 19658038400) (.leaf 19893182400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21117610800 (.node 20563342800 (.node 20369349000 (.node 20223853650 (.leaf 20175355200) .empty) (.leaf 20528071200)) (.node 20692672000 (.leaf 20640940320) (.leaf 20718537840))) (.node 21998896920 (.node 21649708080 (.leaf 21209988800) (.leaf 21727305600)) (.node 22281573600 (.leaf 22244622400) (.leaf 22348085760))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20078358300 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23611816800 (.node 22988265300 (.node 22891268400 (.node 22813670880 (.leaf 22761939200) .empty) (.leaf 22946695200)) (.node 23133760650 (.leaf 23085262200) (.leaf 23279256000))) (.node 24014390400 (.node 23744841120 (.leaf 23690066400) (.leaf 23796572800)) (.node 24760663200 (.leaf 24511687200) (.leaf 24775779600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26030440800 (.node 25865840000 (.node 25395552000 (.node 25333308000 (.leaf 24908803920) .empty) (.leaf 25440901200)) (.node 25917571680 (.leaf 25898172300) (.leaf 25995169200))) (.node 26189163000 (.node 26072766720 (.leaf 26043667650) (.leaf 26154928800)) (.node 26538351840 (.leaf 26383156800) (.leaf 26604864000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24831206400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22614134400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28064436400 (.node 27269985600 (.node 26937424800 (.node 26900473600 (.leaf 26709883200) .empty) (.leaf 27003936960)) (.node 27469522080 (.leaf 27300218400) (.leaf 27935107200))) (.node 28808079300 (.node 28472320800 (.leaf 28090302240) (.leaf 28651392000)) (.node 28905076200 (.leaf 28830463200) (.leaf 29009534400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 58780121400 (.node 58621399200 (.node 58508530080 (.node 58489130700 (.leaf 58456798400) .empty) (.leaf 58586127600)) (.node 58663725120 (.leaf 58634626050) (.leaf 58745887200))) (.node 59256288000 (.node 59129310240 (.leaf 58974115200) (.leaf 59195822400)) (.node 59567508000 (.leaf 59528383200) (.leaf 59594895360))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29099070000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 61383722400 (.node 60655394800 (.node 60060480480 (.node 59860944000 (.leaf 59750090400) .empty) (.leaf 60526065600)) (.node 61242350400 (.leaf 60681260640) (.leaf 61302040800))) (.node 61544533050 (.node 61421421600 (.leaf 61399037700) (.leaf 61496034600)) (.node 61690028400 (.leaf 61600492800) (.leaf 61779564000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 63785161440 (.node 63186552000 (.node 62495848800 (.node 62316777600 (.leaf 62137706400) .empty) (.leaf 62853991200)) (.node 63488880000 (.leaf 63319576320) (.leaf 63519112800))) (.node 64123768800 (.node 63888624800 (.leaf 63851673600) (.leaf 64079215200)) (.node 64250746560 (.leaf 64184234400) (.leaf 64308944700))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 61958635200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 59620761200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26665329600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17728048800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 65393546400 (.node 64890926100 (.node 64793929200 (.node 64758657600 (.leaf 64599935400) .empty) (.leaf 64871526720)) (.node 64949124240 (.leaf 64923258400) (.leaf 65348197200))) (.node 66028435200 (.node 65957892000 (.node 65880294480 (.leaf 65455790400) .empty) (.leaf 66013318800)) (.node 66992525600 (.leaf 66277411200) (.leaf 67044257280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 67975427520 (.node 67800833100 (.node 67655337750 (.node 67509842400 (.leaf 67177281600) .empty) (.leaf 67703836200)) (.node 67897830000 (.leaf 67842403200) (.leaf 67920652800))) (.node 68857588800 (.node 68507524800 (.leaf 68027159200) (.leaf 68544476000)) (.node 69139390320 (.leaf 69061792800) (.leaf 69579109600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 67099032000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 70613743200 (.node 70225755600 (.node 70096426400 (.node 70070560560 (.leaf 69671487600) .empty) (.leaf 70148158080)) (.node 70419749400 (.leaf 70261027200) (.leaf 70565244750))) (.node 71131060000 (.node 70835450400 (.leaf 70710740100) (.leaf 70895916000)) (.node 71500572000 (.leaf 71234523360) (.leaf 71530804800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 73200327200 (.node 72523836000 (.node 72165693600 (.node 71833132800 (.leaf 71700108480) .empty) (.leaf 72344764800)) (.node 72881978400 (.leaf 72702907200) (.leaf 73061049600))) (.node 73419192000 (.node 73252058880 (.leaf 73240120800) (.leaf 73329656400)) (.node 73523650200 (.leaf 73475151750) (.leaf 73620647100))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 71553081600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 69626138400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 75269594400 (.node 74338424160 (.node 74234960800 (.node 73994778000 (.leaf 73808935200) .empty) (.leaf 74260826640)) (.node 74630556000 (.leaf 74493619200) (.leaf 75158740800))) (.node 75823862400 (.node 75452176800 (.node 75424789440 (.leaf 75398923600) .empty) (.leaf 75491301600)) (.node 76156423200 (.leaf 75890374560) (.leaf 76239563400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 76821544800 (.node 76433557200 (.node 76385058750 (.node 76355959680 (.leaf 76331455200) .empty) (.leaf 76398285600)) (.node 76530554100 (.leaf 76488984000) (.leaf 76627551000))) (.node 77519922480 (.node 77442324960 (.leaf 77033174400) (.leaf 77468190800)) (.node 77652946800 (.leaf 77597520000) (.leaf 77668063200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 76273797600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 79343464200 (.node 78937840800 (.node 78632153600 (.node 78528690240 (.leaf 78451092720) .empty) (.leaf 78800281560)) (.node 79149470400 (.leaf 79026948000) (.leaf 79294965750))) (.node 79615055520 (.node 79482031200 (.leaf 79440461100) (.leaf 79537458000)) (.node 79731451800 (.leaf 79666787200) (.leaf 79814592000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 82253371200 (.node 81736054400 (.node 80701420800 (.node 80546225760 (.leaf 80147152800) .empty) (.leaf 81710188560)) (.node 82059377400 (.leaf 81976237200) (.leaf 82162080000))) (.node 82641358800 (.node 82447365000 (.leaf 82350368100) (.leaf 82535544000)) (.node 82770688000 (.leaf 82718956320) (.leaf 82874151360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 80080640640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 78302952000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 73717644000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 83626250400 (.node 83288004800 (.node 83170432800 (.node 83140200000 (.leaf 83089036800) .empty) (.leaf 83268108000)) (.node 83447179200 (.leaf 83339736480) (.leaf 83472760800))) (.node 84270906720 (.node 84137882400 (.node 83984392800 (.leaf 83805321600) .empty) (.leaf 84163464000)) (.node 84342535200 (.leaf 84322638400) (.leaf 84440210400))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 85357272000 (.node 84969284400 (.node 84839955200 (.node 84736491840 (.leaf 84626942400) .empty) (.leaf 84891686880)) (.node 85163278200 (.leaf 85075099200) (.leaf 85260275100))) (.node 85874588800 (.node 85551265800 (.leaf 85405770450) (.leaf 85634406000)) (.node 86299527600 (.leaf 85900454640) (.leaf 86500814400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 84470443200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 88128612000 (.node 87879191400 (.node 87530002560 (.node 87463490400 (.leaf 87064417440) .empty) (.leaf 87796051200)) (.node 87995587680 (.leaf 87943856000) (.leaf 88073185200))) (.node 88461172800 (.node 88267179000 (.leaf 88170182100) (.leaf 88315677450)) (.node 88926757920 (.leaf 88793733600) (.leaf 88978489600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 91080089100 (.node 90090720720 (.node 89957696400 (.node 89942580000 (.leaf 89307691200) .empty) (.leaf 90013123200)) (.node 90577468800 (.leaf 90515224800) (.leaf 90789098400))) (.node 91225584450 (.node 91177086000 (.leaf 91121659200) (.leaf 91212357600)) (.node 91279188000 (.leaf 91254683520) (.leaf 91336845600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 89081952960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 86909222400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 92341048800 (.node 92119341600 (.node 91786780800 (.node 91720268640 (.leaf 91565073600) .empty) (.leaf 91847246400)) (.node 92185853760 (.leaf 92158466400) (.leaf 92211719600))) (.node 93000627720 (.node 92651438880 (.leaf 92451902400) (.leaf 92980087200)) (.node 93246353200 (.leaf 93117024000) (.leaf 93272219040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 94280986800 (.node 94012380000 (.node 93974680800 (.node 93892999200 (.leaf 93615865200) .empty) (.leaf 93989996100)) (.node 94135491450 (.leaf 94086993000) (.leaf 94191451200))) (.node 94549593600 (.node 94370522400 (.leaf 94358584320) (.leaf 94410316000)) (.node 94907736000 (.leaf 94728664800) (.leaf 95086807200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 93349816560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 96714727200 (.node 96110071200 (.node 95910534720 (.node 95777510400 (.leaf 95444949600) .empty) (.leaf 96079838400)) (.node 96442632000 (.leaf 96376119840) (.leaf 96479583200))) (.node 97045398450 (.node 96899903100 (.leaf 96775192800) (.leaf 96996900000)) (.node 97349616000 (.leaf 97190893800) (.leaf 97384887600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 99066167200 (.node 98471252880 (.node 97939155600 (.node 97540082640 (.leaf 97514216800) .empty) (.leaf 97984504800)) (.node 98753054400 (.leaf 98548850400) (.leaf 98868369600))) (.node 99768240000 (.node 99635215680 (.leaf 99583484000) (.leaf 99689990400)) (.node 99906807000 (.leaf 99809810100) (.leaf 100100800800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 97462485120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 95265878400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 91371079800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 82983700800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 64405941600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 70 33256080000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (70 * (maximumGapScale / 10) : ℕ) 87463490400 =
      [0, 7316337600, 9311702400, 11972188800, 16960600800, 22946695200, 24609499200, 38244492000, 43898025600, 48221316000, 51879484800, 51879484800, 85135564800, 99435679200, 103426408800, 104091530400, 109079942400, 110742746400, 123712617600, 125707982400, 133689441600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 70 87463490400 = 33256080000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 70 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 70 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 70 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 70 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 70 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 70 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 70 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 70 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 70 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 70 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 70 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 70 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 70 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 70 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 70 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 70 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 70 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 70 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 70 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 70 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 70 20 phases = true := by
  decide +kernel

theorem exactSample_61_70 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ)/10) =
      ((33256080000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 70 (by decide) 33256080000 87463490400 phases ?_ phasesBound witnessGap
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
