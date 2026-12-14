import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1629547920 (.node 888844320 (.node 301260960 (.leaf 0) (.leaf 465585120)) (.node 1134863730 (.leaf 931170240) (.leaf 1396755360))) (.node 2327925600 (.node 2184668640 (.leaf 2095133040) (.leaf 2292111360)) (.node 2560718160 (.leaf 2454903360) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3259095840 (.node 3047466240 (.node 2851708860 (.leaf 2848285440) (.leaf 3026303280)) (.node 3210086880 (.leaf 3142699560) .empty)) (.node 3957473520 (.node 3491888400 (.leaf 3433690260) (.leaf 3724680960)) (.node 4190266080 (.leaf 4025941920) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2793510720 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6016792320 (.node 5354228880 (.node 4859544690 (.leaf 4655851200) (.leaf 5121436320)) (.node 5909349600 (.leaf 5819814000) .empty)) (.node 6285399120 (.node 6124235040 (.leaf 6052606560) (.leaf 6179584320)) (.node 6576389820 (.leaf 6518191680) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7682154480 (.node 7204317120 (.node 6867380520 (.leaf 6772147200) (.leaf 6983776800)) (.node 7449361920 (.leaf 7216569360) .empty)) (.node 8380532160 (.node 7914947040 (.leaf 7750622880) (.leaf 8338206240)) (.node 8846117280 (.leaf 8584225650) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6750984240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4613525280 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10242872640 (.node 9741473280 (.node 9544494960 (.leaf 8962513560) (.leaf 9634030560)) (.node 9848916000 (.leaf 9777287520) (.leaf 10010080080))) (.node 10592061480 (.node 10475665200 (.leaf 10301070780) (.leaf 10496828160)) (.node 10928998080 (.leaf 10708457760) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12570798240 (.node 12062887200 (.node 11475303840 (.leaf 11406835440) (.leaf 11639628000)) (.node 12308906610 (.leaf 12105213120) .empty)) (.node 13269175920 (.node 12655450080 (.leaf 12652960320) (.leaf 12687194520)) (.node 13501968480 (.leaf 13466154240) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11174042880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14316742440 (.node 14083949880 (.node 13967553600 (.leaf 13734761040) (.leaf 14025751740)) (.node 14221509120 (.leaf 14200346160) .empty)) (.node 15131516400 (.node 14898723840 (.leaf 14433138720) (.leaf 14923228320)) (.node 15787568160 (.leaf 15364308960) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17190835200 (.node 16377641280 (.node 16062686640 (.leaf 16033587570) (.leaf 16295479200)) (.node 16411875480 (.leaf 16380131040) .empty)) (.node 17459442000 (.node 17298277920 (.leaf 17226649440) (.leaf 17405720640)) (.node 17692234560 (.leaf 17555297760) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15829894080 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13573596960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8928279360 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19088989920 (.node 18157819680 (.node 17946190080 (.leaf 17925027120) (.leaf 18041423400)) (.node 18647909280 (.leaf 18623404800) (.leaf 18856197360))) (.node 19787367600 (.node 19512249120 (.leaf 19467277830) (.leaf 19554575040)) (.node 20102322240 (.leaf 20020160160) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21279978720 (.node 21022958880 (.node 20915516160 (.leaf 20136556440) (.leaf 20951330400)) (.node 21184122960 (.leaf 21130401600) .empty)) (.node 21670871040 (.node 21475113660 (.leaf 21416915520) (.leaf 21649708080)) (.node 21882500640 (.leaf 21766104360) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20104812000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23744841120 (.node 23191958790 (.node 22642139520 (.leaf 22580878320) (.leaf 22813670880)) (.node 23512048560 (.leaf 23279256000) .empty)) (.node 24676011360 (.node 23861237400 (.leaf 23829492960) (.leaf 24210426240)) (.node 24855082560 (.leaf 24747639840) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25607181600 (.node 25374389040 (.node 25141596480 (.leaf 25004659680) (.leaf 25199794620)) (.node 25490785320 (.leaf 25395552000) .empty)) (.node 26305559280 (.node 26072766720 (.leaf 25988114880) (.leaf 26182316160)) (.node 26538351840 (.leaf 26366820480) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24908803920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22348085760 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28579763520 (.node 27585918360 (.node 27469522080 (.leaf 27003936960) (.leaf 27554173920)) (.node 28400692320 (.leaf 27935107200) (.leaf 28472320800))) (.node 28749881160 (.node 28687206240 (.leaf 28633484880) (.leaf 28729340640)) (.node 28924475580 (.leaf 28866277440) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30361050720 (.node 29797447680 (.node 29331862560 (.leaf 29215466280) (.leaf 29712795840)) (.node 30263032800 (.leaf 29906997120) .empty)) (.node 31278854880 (.node 30728617920 (.leaf 30641320710) (.leaf 31194203040)) (.node 31659788160 (.leaf 31310599320) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29120232960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32649156540 (.node 32358165840 (.node 32197001760 (.leaf 32125373280) (.leaf 32304444480)) (.node 32590958400 (.leaf 32411887200) .empty)) (.node 33437476800 (.node 33056543520 (.leaf 32844913920) (.leaf 33405732360)) (.node 33631678080 (.leaf 33522128640) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 35035280280 (.node 34809334560 (.node 34366001670 (.leaf 34085731680) (.leaf 34453298880)) (.node 35003535840 (.leaf 34918884000) .empty)) (.node 36029125440 (.node 35791856100 (.leaf 35384469120) (.leaf 35850054240)) (.node 72398486160 (.leaf 36082846800) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33987713760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 32067175140 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26916639750 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17750432700 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 73096863840 (.node 72842908320 (.node 72680287680 (.leaf 72631278720) (.leaf 72747675000)) (.node 73038665700 (.leaf 72864071280) (.leaf 73042089120))) (.node 73705705920 (.node 73562448960 (.leaf 73435471200) (.leaf 73598263200)) (.node 73813148640 (.leaf 73795241520) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 75890374560 (.node 74959204320 (.node 74464520130 (.leaf 74260826640) (.leaf 74493619200)) (.node 75424789440 (.leaf 75001530240) .empty)) (.node 76472355960 (.node 76181365260 (.leaf 76123167120) (.leaf 76355959680)) (.node 76674517920 (.leaf 76588752240) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 74028034080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 77519922480 (.node 77287129920 (.node 76821544800 (.leaf 76766770080) (.leaf 77160152160)) (.node 77430386880 (.leaf 77322944160) .empty)) (.node 77985507600 (.node 77752715040 (.leaf 77537829600) (.leaf 77944426560)) (.node 78218300160 (.leaf 78189201090) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 80080640640 (.node 79615055520 (.node 79149470400 (.leaf 78726211200) (.leaf 79318774080)) (.node 79906046220 (.leaf 79847848080) .empty)) (.node 80491451040 (.node 80313433200 (.leaf 80197036920) (.leaf 80399198880)) (.node 80884833120 (.leaf 80546225760) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 78683885280 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 76763346660 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 81942981120 (.node 81477396000 (.node 81244603440 (.leaf 81155067840) (.leaf 81262510560)) (.node 81710188560 (.leaf 81669107520) (.leaf 81913882050))) (.node 82874151360 (.node 82408566240 (.leaf 82292169960) (.leaf 82450892160)) (.node 83339736480 (.leaf 83043455040) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 84609514080 (.node 84038114160 (.node 83805321600 (.leaf 83630727180) (.leaf 83921717880)) (.node 84393429120 (.leaf 84270906720) .empty)) (.node 84987191520 (.node 84879748800 (.leaf 84736491840) (.leaf 84969284400)) (.node 85202076960 (.leaf 85094634240) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 83572529040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 86571444960 (.node 86016850920 (.node 85638563010 (.leaf 85434869520) (.leaf 85667662080)) (.node 86175573120 (.leaf 86133247200) .empty)) (.node 87297210000 (.node 86768136000 (.leaf 86598832320) (.leaf 87064417440)) (.node 87413606280 (.leaf 87355408140) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 88604429760 (.node 88118110080 (.node 87762795120 (.leaf 87646398840) (.leaf 87995587680)) (.node 88461172800 (.leaf 88334195040) .empty)) (.node 88926757920 (.node 88711872480 (.leaf 88693965360) (.leaf 88819315200)) (.node 89159550480 (.leaf 89118469440) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 87530002560 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 85393788480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 81011810880 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 91021890960 (.node 90296125920 (.node 89741531880 (.leaf 89392343040) (.leaf 89857928160)) (.node 90492816960 (.leaf 90323513280) (.leaf 90789098400))) (.node 91487476080 (.node 91254683520 (.leaf 91080089100) (.leaf 91371079800)) (.node 92058876000 (.leaf 91720268640) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 93117024000 (.node 92543996160 (.node 92418646320 (.leaf 92185853760) (.leaf 92436553440)) (.node 92796934230 (.leaf 92651438880) .empty)) (.node 94048194240 (.node 93582609120 (.leaf 93466212840) (.leaf 94020806880)) (.node 94513779360 (.leaf 94217497920) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 92112340320 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 95783556960 (.node 95198463360 (.node 94979364480 (.leaf 94804770060) (.leaf 95095760760)) (.node 95444949600 (.leaf 95212157040) .empty)) (.node 96161234400 (.node 95910534720 (.leaf 95837021280) (.leaf 96143327280)) (.node 96376119840 (.leaf 96268677120) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 97942178880 (.node 97540082640 (.node 97190893800 (.leaf 96841704960) (.leaf 97307290080)) (.node 97772875200 (.leaf 97745487840) .empty)) (.node 98704045440 (.node 98471252880 (.leaf 98238460320) (.leaf 98529451020)) (.node 98923144320 (.leaf 98820441720) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 96521615190 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 94746571920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 100100800800 (.node 99831251520 (.node 99508237920 (.leaf 99169630560) (.leaf 99635215680)) (.node 99885915360 (.leaf 99868008240) (.leaf 99993358080))) (.node 101264763600 (.node 100566385920 (.leaf 100246296150) (.leaf 100915574760)) (.node 101666859840 (.leaf 101497556160) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 102661518960 (.node 102428726400 (.node 102195933840 (.leaf 102079537560) (.leaf 102254131980)) (.node 102647825280 (.leaf 102545122680) .empty)) (.node 103825481760 (.node 103592689200 (.leaf 103555932480) (.leaf 103718039040)) (.node 104291066880 (.leaf 103970977110) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 101963141280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 105920614800 (.node 105396831540 (.node 105222237120 (.leaf 104989444560) (.leaf 105391540800)) (.node 105687822240 (.leaf 105455029680) .empty)) (.node 106372506240 (.node 105984103680 (.leaf 105978812940) (.leaf 106153407360)) (.node 106735388760 (.leaf 106386199920) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 108364936680 (.node 107695658070 (.node 107550162720 (.leaf 107442720000) (.leaf 107657605440)) (.node 108015747840 (.leaf 107782955280) .empty)) (.node 109121512500 (.node 108946918080 (.leaf 108714125520) (.leaf 109116221760)) (.node 109412503200 (.leaf 109179710640) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 107317370160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 104640255720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 98936838000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 89363243970 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 72456684300 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 63 8 31077806760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 95095760760 =
      [0, 0, 14083949880, 19903763880, 29797447680, 31426995600, 36082846800, 45045360360, 48537248760, 49701211560, 54939044160, 57266969760, 61108047000, 62272009800, 63552368880, 64599935400, 95677742160, 95677742160, 123030867960, 137929591800, 139675536000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 8 95095760760 = 31077806760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 63 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 63 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 63 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 63 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 63 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 63 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 63 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 63 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 63 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 63 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 63 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 63 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 63 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 63 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 63 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 63 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 63 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 63 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 63 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 63 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 63 8 20 phases = true := by
  decide +kernel

theorem exactSample_63_8 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((31077806760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 63 8 (by decide) 31077806760 95095760760 phases ?_ phasesBound witnessGap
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
