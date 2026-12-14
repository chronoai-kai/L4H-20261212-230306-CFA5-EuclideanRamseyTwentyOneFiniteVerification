import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 387987600 (.node 205405200 (.node 105814800 (.leaf 0) (.leaf 166280400)) (.node 290990700 (.leaf 232792560) (.leaf 306306000))) (.node 831402000 (.node 698377680 (.leaf 581981400) (.leaf 740703600)) (.node 1163962800 (.leaf 997682400) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1745944200 (.node 1629547920 (.node 1454953500 (.leaf 1396755360) (.leaf 1551950400)) (.node 1711710000 (.leaf 1662804000) .empty)) (.node 2161645200 (.node 1939938000 (.leaf 1829084400) (.leaf 2095133040)) (.node 2433740400 (.leaf 2327925600) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1375592400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3068629200 (.node 2826766800 (.node 2618916300 (.leaf 2560718160) (.leaf 2715913200)) (.node 3026303280 (.leaf 2909907000) .empty)) (.node 3637383750 (.node 3218014800 (.leaf 3159327600) (.leaf 3491888400)) (.node 3724680960 (.leaf 3703518000) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4338406800 (.node 4039635600 (.node 3957473520 (.leaf 3859455600) (.leaf 3990729600)) (.node 4267863600 (.leaf 4073869800) .empty)) (.node 4822131600 (.node 4655851200 (.leaf 4423058640) (.leaf 4801346550)) (.node 4946841900 (.leaf 4888643760) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3782879100 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2494206000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5487253200 (.node 5354228880 (.node 5154692400 (.leaf 5084679600) (.leaf 5237832600)) (.node 5431826400 (.leaf 5396554800) .empty)) (.node 6031443600 (.node 5819814000 (.leaf 5545940400) (.leaf 5965309350)) (.node 6110804700 (.leaf 6052606560) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7100173080 (.node 6750984240 (.node 6595789200 (.leaf 6401795400) (.leaf 6666332400)) (.node 7052245200 (.leaf 6983776800) .empty)) (.node 7274767500 (.node 7150057200 (.leaf 7129272150) (.leaf 7216569360)) (.node 7482618000 (.leaf 7371764400) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6318655200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8380532160 (.node 8147739600 (.node 7759752000 (.leaf 7682154480) (.leaf 7815178800)) (.node 8359369200 (.leaf 8293234950) .empty)) (.node 8637829200 (.node 8558550000 (.leaf 8480300400) (.leaf 8613324720)) (.node 8729721000 (.leaf 8646580800) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9699690000 (.node 9477982800 (.node 9311702400 (.leaf 8994258000) (.leaf 9380170800)) (.node 9629146800 (.leaf 9544494960) .empty)) (.node 10475665200 (.node 10010080080 (.leaf 9863053200) (.leaf 10143104400)) (.node 10808226000 (.leaf 10687294800) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8923714800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7565758200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5043838800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 23512048560 (.node 11406835440 (.node 11251640400 (.leaf 10941250320) (.leaf 11322183600)) (.node 23445536400 (.leaf 11639628000) .empty)) (.node 23977633680 (.node 23778097200 (.leaf 23667243600) (.leaf 23861237400)) (.node 24198174000 (.leaf 24152228100) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 25141596480 (.node 24866478000 (.node 24580155600 (.leaf 24443218800) (.leaf 24609499200)) (.node 25025200200 (.leaf 24908803920) .empty)) (.node 25374389040 (.node 25257992760 (.leaf 25219194000) (.leaf 25316190900)) (.node 25440901200 (.leaf 25401776400) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 24210426240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 26189163000 (.node 25995169200 (.node 25773462000 (.leaf 25607181600) (.leaf 25839974160)) (.node 26136255600 (.leaf 26106022800) .empty)) (.node 26538351840 (.node 26334658350 (.leaf 26305559280) (.leaf 26480153700)) (.node 26908081200 (.leaf 26771144400) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27644116500 (.node 27498621150 (.node 27353125800 (.leaf 27194403600) (.leaf 27469522080)) (.node 27602546400 (.leaf 27547119600) .empty)) (.node 27829292400 (.node 27751323600 (.leaf 27702314640) (.leaf 27768826800)) (.node 28101387600 (.leaf 27935107200) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 26937424800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 25501366800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28662583950 (.node 28464181200 (.node 28414386000 (.leaf 28323094800) (.leaf 28433948400)) (.node 28633484880 (.leaf 28517088600) .empty)) (.node 29099070000 (.node 28808079300 (.leaf 28766509200) (.leaf 28976547600)) (.node 29681051400 (.leaf 29564655120) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30157218000 (.node 29930472000 (.node 29875045200 (.leaf 29826546750) (.leaf 29920690800)) (.node 30030240240 (.leaf 29972042100) .empty)) (.node 30742311600 (.node 30495825360 (.leaf 30263032800) (.leaf 30651020400)) (.node 30792106800 (.leaf 30761874000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29797447680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32008977000 (.node 31426995600 (.node 30990509550 (.leaf 30961410480) (.leaf 31094434800)) (.node 31892580720 (.leaf 31814983200) .empty)) (.node 32258397600 (.node 32202970800 (.leaf 32125373280) (.leaf 32248616400)) (.node 32590958400 (.leaf 32529697200) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33422360400 (.node 33120032400 (.node 33056543520 (.leaf 32978946000) (.leaf 33089799600)) (.node 33289336080 (.leaf 33172939800) .empty)) (.node 34336902600 (.node 34087482000 (.leaf 33754921200) (.leaf 34220506320)) (.node 34420042800 (.leaf 34389810000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32823750960 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30845014200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 28167899760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10886475600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35384469120 (.node 34918884000 (.node 34586323200 (.leaf 34530896400) (.leaf 34686091440)) (.node 35261226000 (.leaf 35251444800) (.leaf 35306871600))) (.node 35617261680 (.node 35447958000 (.leaf 35417725200) (.leaf 35500865400)) (.node 36082846800 (.leaf 35694859200) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37246809600 (.node 36747968400 (.node 36664828200 (.leaf 36548431920) (.leaf 36717735600)) (.node 37014017040 (.leaf 36858822000) .empty)) (.node 37579370400 (.node 37352624400 (.leaf 37308070800) (.leaf 37479602160)) (.node 37634797200 (.leaf 37589151600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36415407600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 38701763100 (.node 38022784800 (.node 37828791000 (.leaf 37712394720) (.leaf 37945187280)) (.node 38533294800 (.leaf 38410772400) .empty)) (.node 38992753800 (.node 38847258450 (.leaf 38743333200) (.leaf 38876357520)) (.node 39075894000 (.leaf 39045661200) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 39865725900 (.node 39680550000 (.node 39341942640 (.leaf 39186747600) (.leaf 39574735200)) (.node 39807527760 (.leaf 39741015600) .empty)) (.node 40040320320 (.node 39962722800 (.leaf 39907296000) (.leaf 40011221250)) (.node 40273112880 (.leaf 40156716600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 39095456400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37683295650 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 41320679400 (.node 41071258800 (.node 40738698000 (.leaf 40601761200) (.leaf 41029688700)) (.node 41204283120 (.leaf 41175184050) .empty)) (.node 41514673200 (.node 41403819600 (.leaf 41373586800) (.leaf 41423382000)) (.node 41736380400 (.leaf 41669868240) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 42339146850 (.node 42135453360 (.node 42068941200 (.leaf 42008475600) (.leaf 42086444400)) (.node 42290648400 (.leaf 42193651500) .empty)) (.node 42900343200 (.node 42484642200 (.leaf 42368245920) (.leaf 42643364400)) (.node 43066623600 (.leaf 42929686800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 41902660800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 43731745200 (.node 43532208720 (.node 43357614300 (.leaf 43311668400) (.leaf 43415812440)) (.node 43701512400 (.leaf 43648605000) .empty)) (.node 44230586400 (.node 43997793840 (.leaf 43842598800) (.leaf 44064306000)) (.node 44396866800 (.leaf 44336401200) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 44971290000 (.node 44696171520 (.node 44521577100 (.leaf 44463378960) (.leaf 44618574000)) (.node 44928964080 (.leaf 44812567800) .empty)) (.node 45627341760 (.node 45394549200 (.leaf 45228268800) (.leaf 45606178800)) (.node 45782536800 (.leaf 45685539900) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 44435991600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 43299416160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 40572417600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 46558512000 (.node 46170524400 (.node 45976530600 (.leaf 45942296400) (.leaf 46059670800)) (.node 46392231600 (.leaf 46325719440) .empty)) (.node 46791304560 (.node 46724792400 (.leaf 46664326800) (.leaf 46763917200)) (.node 46864818000 (.leaf 46849502700) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 47722474800 (.node 47299215600 (.node 47140493400 (.leaf 47057353200) (.leaf 47256889680)) (.node 47556194400 (.leaf 47389914000) .empty)) (.node 48090042000 (.node 47955267360 (.leaf 47934104400) (.leaf 48013465500)) (.node 48188059920 (.leaf 48110462400) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 46946499600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 49031932950 (.node 48498450000 (.node 48304456200 (.leaf 48270222000) (.leaf 48387596400)) (.node 48886437600 (.leaf 48653645040) .empty)) (.node 49274425200 (.node 49119230160 (.leaf 49052718000) (.leaf 49177428300)) (.node 49468419000 (.leaf 49385278800) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 50283192960 (.node 50050400400 (.node 49717839600 (.leaf 49627141200) (.leaf 49776526800)) (.node 50262030000 (.leaf 50195895750) .empty)) (.node 50826375600 (.node 50549241600 (.leaf 50341391100) (.leaf 50632381800)) (.node 50981570640 (.leaf 50896918800) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 49584815280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 48221316000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 51643191600 (.node 51447155760 (.node 51359858550 (.leaf 51282831600) (.leaf 51380643600)) (.node 51602350800 (.leaf 51505353900) .empty)) (.node 51955066800 (.node 51796344600 (.leaf 51713204400) (.leaf 51912740880)) (.node 52045765200 (.leaf 51990338400) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 52710886800 (.node 52589955600 (.node 52494722280 (.leaf 52378326000) (.leaf 52523821350)) (.node 52669316700 (.leaf 52611118560) .empty)) (.node 52960307400 (.node 52868415600 (.leaf 52843911120) (.leaf 52877167200)) (.node 53224844400 (.leaf 53154301200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 52104452400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 54041130000 (.node 53775081360 (.node 53687784150 (.leaf 53610757200) (.leaf 53708569200)) (.node 53930276400 (.leaf 53859733200) .empty)) (.node 54706251600 (.node 54240666480 (.leaf 54124270200) (.leaf 54373690800)) (.node 55038812400 (.leaf 54917881200) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 56187658800 (.node 55637421840 (.node 55482226800 (.leaf 55171836720) (.leaf 55552770000)) (.node 56103006960 (.leaf 55870214400) .empty)) (.node 56623366800 (.node 56421565200 (.leaf 56258202000) (.leaf 56568592080)) (.node 57034177200 (.leaf 56701616400) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 55117062000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 53542288800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 51214363200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 45860134320 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34453298880 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 39 95 20951330400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (95 * (maximumGapScale / 10) : ℕ) 10475665200 =
      [0, 0, 20951330400, 23279256000, 23279256000, 23279256000, 30263032800, 30263032800, 41902660800, 41902660800, 44230586400, 44230586400, 48886437600, 48886437600, 58198140000, 58198140000, 58198140000, 58198140000, 72165693600, 72165693600, 79149470400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 95 10475665200 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 39 95 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 39 95 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 39 95 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 39 95 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 39 95 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 39 95 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 39 95 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 39 95 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 39 95 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 39 95 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 39 95 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 39 95 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 39 95 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 39 95 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 39 95 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 39 95 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 39 95 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 39 95 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 39 95 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 39 95 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 39 95 20 phases = true := by
  decide +kernel

theorem exactSample_39_95 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 39 95 (by decide) 20951330400 10475665200 phases ?_ phasesBound witnessGap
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
