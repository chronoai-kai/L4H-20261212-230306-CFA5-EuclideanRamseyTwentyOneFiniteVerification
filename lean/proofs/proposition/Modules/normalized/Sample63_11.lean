import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 555120720 (.node 232792560 (.leaf 116396280) (.leaf 257297040)) (.node 814773960 (.leaf 698377680) (.leaf 931170240))) (.node 1593733680 (.node 1492611120 (.leaf 1396755360) (.leaf 1587222000)) (.node 2095133040 (.leaf 1629547920) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3491888400 (.node 2793510720 (.node 2645370000 (.leaf 2632346640) (.leaf 2706213510)) (.node 3108465360 (.leaf 3026303280) .empty)) (.node 3957473520 (.node 3724680960 (.leaf 3670959600) (.leaf 3782879100)) (.node 4677014160 (.leaf 4423058640) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2327925600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5936210280 (.node 5378733360 (.node 4888643760 (.leaf 4859544690) (.leaf 5354228880)) (.node 5819814000 (.leaf 5735162160) .empty)) (.node 6614047440 (.node 6285399120 (.leaf 6052606560) (.leaf 6518191680)) (.node 6715170000 (.leaf 6708658320) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7976208240 (.node 7766806320 (.node 7449361920 (.leaf 7216569360) (.leaf 7753782960)) (.node 7914947040 (.leaf 7827649830) .empty)) (.node 8792395920 (.node 8229901680 (.leaf 8147739600) (.leaf 8613324720)) (.node 8904315420 (.leaf 8846117280) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6750984240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4772247480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10475665200 (.node 9831008880 (.node 9719089380 (.leaf 9544494960) (.leaf 9798450480)) (.node 10010080080 (.leaf 9893683800) (.leaf 10119629520))) (.node 11057646600 (.node 10856598480 (.leaf 10708457760) (.leaf 10941250320)) (.node 11406835440 (.leaf 11174042880) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12875219280 (.node 11872420560 (.node 11830094640 (.leaf 11735483760) (.leaf 11836606320)) (.node 12570798240 (.leaf 12338005680) .empty)) (.node 13097644560 (.node 12949086150 (.leaf 12888242640) (.leaf 13036383360)) (.node 13734761040 (.leaf 13269175920) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11639628000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14840525700 (.node 14200346160 (.node 13967553600 (.leaf 13913832240) (.leaf 14025751740)) (.node 14782327560 (.leaf 14665931280) .empty)) (.node 15131516400 (.node 14952445200 (.leaf 14919886800) (.leaf 15015120120)) (.node 15597101520 (.leaf 15241065840) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16856920080 (.node 16295479200 (.node 15978034800 (.leaf 15829894080) (.leaf 16179082920)) (.node 16761064320 (.leaf 16528271760) .empty)) (.node 17692234560 (.node 17226649440 (.leaf 16993856880) (.leaf 17459442000)) (.node 17996655600 (.leaf 17808630840) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15695119440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13851157320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9078909840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19067826960 (.node 18746647920 (.node 18157819680 (.leaf 18070522470) (.leaf 18390612240)) (.node 18972593640 (.leaf 18856197360) (.leaf 19035268560))) (.node 19787367600 (.node 19147188060 (.leaf 19088989920) (.leaf 19321782480)) (.node 20041323120 (.leaf 19961962020) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21038627610 (.node 20718537840 (.node 20252952720 (.leaf 20136556440) (.leaf 20362502160)) (.node 20951330400 (.leaf 20816555760) .empty)) (.node 21416915520 (.node 21112494480 (.leaf 21099471120) (.leaf 21300519240)) (.node 21882500640 (.leaf 21649708080) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20073881520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 45394549200 (.node 44627703120 (.node 44492478030 (.leaf 44463378960) (.leaf 44579775240)) (.node 44928964080 (.leaf 44675008560) .empty)) (.node 45733156560 (.node 45627341760 (.leaf 45569143620) (.leaf 45681063120)) (.node 46243557360 (.leaf 45860134320) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 47024097120 (.node 46706652720 (.node 46558512000 (.leaf 46383917580) (.leaf 46570764240)) (.node 46791304560 (.leaf 46719676080) .empty)) (.node 47955267360 (.node 47758289040 (.leaf 47722474800) (.leaf 47764800720)) (.node 48420852480 (.leaf 48188059920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 46325719440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22115293200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 49749139440 (.node 49352022720 (.node 48796902000 (.leaf 48653645040) (.leaf 49119230160)) (.node 49613914350 (.leaf 49584815280) (.leaf 49701211560))) (.node 50690579940 (.node 50050400400 (.leaf 49796444880) (.leaf 50515985520)) (.node 50854592880 (.leaf 50748778080) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 51841112400 (.node 51679948320 (.node 51447155760 (.leaf 51364993680) (.leaf 51505353900)) (.node 51828089040 (.leaf 51692200560) .empty)) (.node 52879725360 (.node 52145533440 (.leaf 51912740880) (.leaf 52843911120)) (.node 53254721520 (.leaf 52886237040) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 50981570640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 54473459040 (.node 53918338320 (.node 53658685080 (.leaf 53542288800) (.leaf 53775081360)) (.node 54289675440 (.leaf 54240666480) .empty)) (.node 54870575760 (.node 54735350670 (.leaf 54706251600) (.leaf 54822647880)) (.node 54956951280 (.leaf 54917881200) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 56626790220 (.node 55976029200 (.node 55812016260 (.leaf 55637421840) (.leaf 55870214400)) (.node 56568592080 (.leaf 56103006960) .empty)) (.node 57266969760 (.node 56962548720 (.leaf 56801384640) (.leaf 57034177200)) (.node 57732554880 (.leaf 57703455810) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 55171836720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 53309496240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 48537248760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18009678960 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 59039774640 (.node 58430932560 (.node 58007673360 (.leaf 58001161680) (.leaf 58376157840)) (.node 58780121400 (.leaf 58663725120) (.leaf 58896517680))) (.node 59411111760 (.node 59129310240 (.leaf 59065821360) (.leaf 59362102800)) (.node 59827687920 (.leaf 59594895360) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 60991650720 (.node 60293273040 (.node 60039317520 (.leaf 59992012080) (.leaf 60078387600)) (.node 60933452580 (.leaf 60758858160) .empty)) (.node 61748226540 (.node 61224443280 (.leaf 61097465520) (.leaf 61690028400)) (.node 61922820960 (.leaf 61881739920) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 59856786990 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 63122598000 (.node 62824892130 (.node 62388406080 (.leaf 62155613520) (.leaf 62737594920)) (.node 63086783760 (.leaf 62853991200) .empty)) (.node 63785161440 (.node 63497594160 (.leaf 63129109680) (.leaf 63552368880)) (.node 64017954000 (.leaf 63901557720) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 65199823920 (.node 64716331680 (.node 64250746560 (.leaf 64187257680) (.leaf 64483539120)) (.node 65160753840 (.leaf 64949124240) .empty)) (.node 66113087040 (.node 65880294480 (.leaf 65414709360) (.leaf 66054888900)) (.node 66238436880 (.leaf 66218901840) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 64161210960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 62008586640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 67946328450 (.node 67044257280 (.node 66869662860 (.leaf 66811464720) (.leaf 67003176240)) (.node 67277049840 (.leaf 67130022960) (.leaf 67859031240))) (.node 68250546000 (.node 68208220080 (.leaf 67975427520) (.leaf 68244034320)) (.node 68673805200 (.leaf 68619030480) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 69727497840 (.node 69308694000 (.node 69139390320 (.leaf 69022994040) (.leaf 69282647280)) (.node 69604975440 (.leaf 69372182880) .empty)) (.node 70508758320 (.node 70070560560 (.leaf 69837768000) (.leaf 70321260240)) (.node 71001730800 (.leaf 70536145680) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 68906597760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72124612560 (.node 71467315920 (.node 71340338160 (.leaf 71234523360) (.leaf 71359873200)) (.node 71991099180 (.leaf 71932901040) .empty)) (.node 72980467560 (.node 72398486160 (.leaf 72165693600) (.leaf 72864071280)) (.node 73329656400 (.leaf 73067764770) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74430130320 (.node 74144430360 (.node 73795241520 (.leaf 73446052680) (.leaf 74028034080)) (.node 74404083600 (.leaf 74260826640) .empty)) (.node 74959204320 (.node 74726411760 (.leaf 74493619200) (.leaf 74848934160)) (.node 75442696560 (.leaf 75191996880) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 73371982320 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71176325220 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 66345879600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 77054337360 (.node 76355959680 (.node 76035869910 (.leaf 75657582000) (.leaf 76123167120)) (.node 76481309520 (.leaf 76461774480) (.leaf 76588752240))) (.node 77446409040 (.node 77246048880 (.leaf 77112535500) (.leaf 77287129920)) (.node 77985507600 (.leaf 77519922480) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 79265866680 (.node 78916677840 (.node 78451092720 (.leaf 78189201090) (.leaf 78493418640)) (.node 79149470400 (.leaf 79135776720) .empty)) (.node 79615055520 (.node 79525519920 (.leaf 79382262960) (.leaf 79551566640)) (.node 80080640640 (.leaf 79847848080) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 78101903880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 81602745840 (.node 81244603440 (.node 80779018320 (.leaf 80751630960) (.leaf 81157306230)) (.node 81583210800 (.leaf 81477396000) .empty)) (.node 82408566240 (.node 82175773680 (.leaf 81710188560) (.leaf 82233971820)) (.node 82641358800 (.leaf 82567845360) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 84387303000 (.node 84038114160 (.node 83223340200 (.leaf 83106943920) (.leaf 83572529040)) (.node 84270906720 (.leaf 84257213040) .empty)) (.node 84969284400 (.node 84673002960 (.leaf 84503699280) (.leaf 84736491840)) (.node 85202076960 (.leaf 85165320240) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 83048745780 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 80564132880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 86724182160 (.node 86278742550 (.node 85873067280 (.leaf 85731150960) (.leaf 85900454640)) (.node 86598832320 (.leaf 86366039760) (.leaf 86704647120))) (.node 87355408140 (.node 87180813720 (.leaf 86831624880) (.leaf 87297210000)) (.node 88111983960 (.leaf 87762795120) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89508739320 (.node 88801408080 (.node 88344776520 (.leaf 88228380240) (.leaf 88693965360)) (.node 89378649360 (.leaf 89159550480) .empty)) (.node 90090720720 (.node 89794439280 (.leaf 89625135600) (.leaf 89857928160)) (.node 90323513280 (.leaf 90286756560) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 88170182100 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 91720268640 (.node 91138287240 (.node 90852587280 (.leaf 90807005520) (.leaf 91021890960)) (.node 91487476080 (.leaf 91400178870) .empty)) (.node 92302250040 (.node 91845618480 (.leaf 91826083440) (.leaf 91953061200)) (.node 92476844460 (.leaf 92418646320) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 94368284010 (.node 93815401680 (.node 93349816560 (.leaf 93291618420) (.leaf 93466212840)) (.node 94280986800 (.leaf 93922844400) .empty)) (.node 94915875600 (.node 94630175640 (.leaf 94500085680) (.leaf 94746571920)) (.node 95444949600 (.leaf 95212157040) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 92884231440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90556305840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 85685569200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75630194640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 57965347440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 63 11 29331862560) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 87297210000 =
      [0, 931170240, 8380532160, 16295479200, 17692234560, 20951330400, 33522128640, 35850054240, 44230586400, 45627341760, 49817607840, 49817607840, 50283192960, 56801384640, 56801384640, 86133247200, 92185853760, 108481332960, 117327450240, 122448886560, 143400216960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 11 87297210000 = 29331862560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 63 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 63 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 63 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 63 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 63 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 63 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 63 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 63 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 63 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 63 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 63 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 63 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 63 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 63 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 63 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 63 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 63 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 63 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 63 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 63 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 63 11 20 phases = true := by
  decide +kernel

theorem exactSample_63_11 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 63 11 (by decide) 29331862560 87297210000 phases ?_ phasesBound witnessGap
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
