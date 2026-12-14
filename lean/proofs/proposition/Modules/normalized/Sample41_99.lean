import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 590934960 (.node 365816880 (.node 181060880 (.node 41081040 (.leaf 29099070) .empty) (.leaf 232792560)) (.node 465585120 (.leaf 387987600) (.leaf 581981400))) (.node 1105764660 (.node 1008767760 (.node 731633760 (.leaf 594914320) .empty) (.leaf 1030938480)) (.node 1218737520 (.leaf 1163962800) (.leaf 1375592400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2017535520 (.node 1823541720 (.node 1696060080 (.node 1658646990 (.leaf 1629547920) .empty) (.leaf 1808619120)) (.node 1925829360 (.leaf 1862340480) (.leaf 1978736760))) (.node 2476066320 (.node 2211529320 (.leaf 2095133040) (.leaf 2294669520)) (.node 2632346640 (.leaf 2560718160) (.leaf 2660486400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1414662480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3491888400 (.node 3295852560 (.node 3026303280 (.node 2871108240 (.leaf 2735312580) .empty) (.leaf 3259095840)) (.node 3440156720 (.leaf 3300176880) (.leaf 3453089640))) (.node 3841077240 (.node 3647083440 (.leaf 3624912720) (.leaf 3724680960)) (.node 3854010160 (.leaf 3850030800) (.leaf 4060936880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4673758320 (.node 4423058640 (.node 4290034320 (.node 4267863600 (.leaf 4178013840) .empty) (.leaf 4364860500)) (.node 4589339040 (.leaf 4477833360) (.leaf 4634688240))) (.node 5082637560 (.node 4888643760 (.leaf 4681717040) (.leaf 4955155920)) (.node 5184925200 (.leaf 5121436320) (.leaf 5276631360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4084451280 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2715913200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5994408420 (.node 5819814000 (.node 5655489840 (.node 5553765360 (.leaf 5470625160) .empty) (.leaf 5690484800)) (.node 5919582240 (.leaf 5891442480) (.leaf 5975009040))) (.node 6712185480 (.node 6518191680 (.node 6285399120 (.leaf 6218886960) .empty) (.leaf 6699252560)) (.node 6750984240 (.leaf 6715170000) (.leaf 6793310160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7623956340 (.node 7320032720 (.node 7071074010 (.node 6906179280 (.leaf 6884008560) .empty) (.leaf 7113106000)) (.node 7526959440 (.leaf 7343547120) (.leaf 7549130160))) (.node 7932854160 (.node 7848434880 (.leaf 7682154480) (.leaf 7893784080)) (.node 8147739600 (.leaf 7940812880) (.leaf 8214251760))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6833146320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9078909840 (.node 8700621930 (.node 8444021040 (.node 8380532160 (.leaf 8341733400) .empty) (.leaf 8535727200)) (.node 8812861200 (.leaf 8756581680) (.leaf 8914585680))) (.node 9253504260 (.node 9201432240 (.leaf 9150538320) (.leaf 9234104880)) (.node 9477982800 (.leaf 9363434080) (.leaf 9777287520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10475665200 (.node 10143104400 (.node 10052406000 (.node 10010080080 (.leaf 9974265840) .empty) (.leaf 10092242160)) (.node 10330169850 (.leaf 10165275120) (.leaf 10372201840))) (.node 10786055280 (.node 10630860240 (.leaf 10602642960) (.leaf 10741713840)) (.node 10941250320 (.leaf 10883052180) (.leaf 10992982000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9971281320 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8319270960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5354228880 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11639628000 (.node 11406835440 (.node 11199908720 (.node 11191950000 (.leaf 11152879920) .empty) (.leaf 11269898640)) (.node 11600829240 (.leaf 11523231720) (.leaf 11613762160))) (.node 12071957040 (.node 12015677520 (.node 11959717770 (.leaf 11794823040) .empty) (.leaf 12027615600)) (.node 12447555120 (.leaf 12338005680) (.leaf 12512600100))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13402200240 (.node 13233361680 (.node 13036383360 (.node 12761264880 (.leaf 12737078640) .empty) (.leaf 13230377160)) (.node 13311501840 (.leaf 13269175920) (.leaf 13342689360))) (.node 13889956080 (.node 13734761040 (.leaf 13589265690) (.leaf 13861738800)) (.node 14045151120 (.leaf 14000809680) (.leaf 14057089200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12622529920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14898723840 (.node 14528994480 (.node 14366626560 (.node 14224850640 (.leaf 14200346160) .empty) (.leaf 14459004560)) (.node 14859925080 (.leaf 14665931280) (.leaf 14872858000))) (.node 15441906480 (.node 15286711440 (.leaf 15274773360) (.leaf 15331052880)) (.node 15597101520 (.leaf 15470123760) (.leaf 15706650960))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 33289336080 (.node 32978946000 (.node 16295479200 (.node 16098500880 (.leaf 16020360720) .empty) (.leaf 32823750960)) (.node 33189567840 (.leaf 33114741660) (.leaf 33217707600))) (.node 33638524920 (.node 33436362960 (.leaf 33373987920) (.leaf 33488872560)) (.node 33754921200 (.leaf 33727533840) (.leaf 33832518720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15929662320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14142148020 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 34744289580 (.node 34318524240 (.node 34153994160 (.node 34041435120 (.leaf 33987713760) .empty) (.leaf 34191407250)) (.node 34530896400 (.leaf 34474461840) (.leaf 34686091440))) (.node 35118420480 (.node 34841286480 (.leaf 34819115760) (.leaf 34905190320)) (.node 35259119280 (.leaf 35255139920) (.leaf 35268072840))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 36496700240 (.node 35875920080 (.node 35668993360 (.node 35484237360 (.leaf 35462066640) .empty) (.leaf 35820955170)) (.node 36238041840 (.leaf 36082846800) (.leaf 36373837500))) (.node 36781224480 (.node 36703626960 (.leaf 36633083760) (.leaf 36747968400)) (.node 36986629680 (.leaf 36897620760) (.leaf 37014017040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 35384469120 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 38003385420 (.node 37479602160 (.node 37413090000 (.node 37300530960 (.leaf 37183320720) .empty) (.leaf 37450503090)) (.node 37789992240 (.leaf 37505468000) (.leaf 37945187280))) (.node 38164286160 (.node 38100382320 (.leaf 38011699440) (.leaf 38124258480)) (.node 38377516320 (.leaf 38333174880) (.leaf 38410772400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 39135015920 (.node 38676821040 (.node 38527168680 (.node 38518215120 (.leaf 38514235760) .empty) (.leaf 38643564960)) (.node 38791705680 (.leaf 38721162480) (.leaf 38928089200))) (.node 39962722800 (.node 39755796080 (.leaf 39341942640) (.leaf 39892179600)) (.node 40040320320 (.leaf 40007064240) (.leaf 40156716600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 38459781360 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 37091614560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 33924224880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11107530720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 41178417280 (.node 40672185840 (.node 40519599120 (.node 40350710400 (.leaf 40306368960) .empty) (.leaf 40559626800)) (.node 40893893040 (.leaf 40738698000) (.leaf 41049088080))) (.node 41592270720 (.node 41383354320 (.node 41270795280 (.leaf 41204283120) .empty) (.leaf 41500564560)) (.node 41669868240 (.leaf 41636612160) (.leaf 41786264520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 42862930110 (.node 42310047780 (.node 42050801520 (.node 41980258320 (.leaf 41935916880) .empty) (.leaf 42187185040)) (.node 42601038480 (.leaf 42445843440) (.leaf 42807965200))) (.node 43221818640 (.node 43151275440 (.leaf 43014891920) (.leaf 43199647920)) (.node 43415812440 (.leaf 43299416160) (.leaf 43424766000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 41902660800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 43997793840 (.node 43778694960 (.node 43565464800 (.node 43532208720 (.leaf 43483199760) .empty) (.leaf 43609806240)) (.node 43931281680 (.leaf 43842598800) (.leaf 43939595700))) (.node 44492478030 (.node 44365361040 (.leaf 44152988880) (.leaf 44437513120)) (.node 44642450160 (.leaf 44529891120) (.leaf 44759660400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 45704939280 (.node 45309897360 (.node 45045360360 (.node 44956351440 (.leaf 44928964080) .empty) (.leaf 45195012720)) (.node 45494317440 (.leaf 45466177680) (.leaf 45569143620))) (.node 46273987760 (.node 46122025950 (.leaf 45860134320) (.leaf 46134007920)) (.node 46458743760 (.leaf 46325719440) (.leaf 46480914480))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 44851366560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 43428745360 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 47412084720 (.node 47101694640 (.node 46687841200 (.node 46683861840 (.leaf 46674908280) .empty) (.leaf 46824560640)) (.node 47198691540 (.leaf 47123865360) (.leaf 47256889680))) (.node 47955267360 (.node 47788986960 (.node 47751573870 (.leaf 47468519280) .empty) (.leaf 47901546000)) (.node 48110462400 (.leaf 48018756240) (.leaf 48188059920))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48828239460 (.node 48653645040 (.node 48506618160 (.node 48454108560 (.leaf 48304456200) .empty) (.leaf 48568993200)) (.node 48753413280 (.leaf 48725273520) (.leaf 48808840080))) (.node 49381121790 (.node 49119230160 (.leaf 48964035120) (.leaf 49352022720)) (.node 49393103760 (.leaf 49388779440) (.leaf 49533083600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 48215447280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 50177378160 (.node 49817607840 (.node 49717839600 (.node 49701211560 (.leaf 49584815280) .empty) (.leaf 49740010320)) (.node 49942957680 (.leaf 49934004120) (.leaf 49946937040))) (.node 50515985520 (.node 50382961200 (.leaf 50360790480) (.leaf 50457787380)) (.node 50727615120 (.leaf 50570760240) (.leaf 50766685200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 51748416720 (.node 51369558240 (.node 51214363200 (.node 51175564440 (.leaf 51048082800) .empty) (.leaf 51277852080)) (.node 51563552040 (.leaf 51447155760) (.leaf 51646692240))) (.node 51984369360 (.node 51828089040 (.leaf 51783411680) (.leaf 51912740880)) (.node 52067935920 (.leaf 52012509120) (.leaf 52087335300))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 50981570640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49546016520 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 46558512000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 53076703680 (.node 52808096880 (.node 52792179440 (.node 52611118560 (.leaf 52378326000) .empty) (.leaf 52805112360)) (.node 52976935440 (.leaf 52843911120) (.leaf 52999106160))) (.node 53436474000 (.node 53206032880 (.node 53202053520 (.leaf 53193099960) .empty) (.leaf 53412959600)) (.node 53619886320 (.leaf 53530036560) (.leaf 53642057040))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 54412197840 (.node 54025781040 (.node 53941361760 (.node 53829856080 (.leaf 53775081360) .empty) (.leaf 53986710960)) (.node 54240666480 (.leaf 54033739760) (.leaf 54307178640))) (.node 54628654080 (.node 54473459040 (.leaf 54434660280) (.leaf 54536947920)) (.node 54905788080 (.leaf 54793548810) (.leaf 55007512560))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 53716883220 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 56064208200 (.node 55346431140 (.node 55271604960 (.node 55243465200 (.leaf 55171836720) .empty) (.leaf 55327031760)) (.node 55637421840 (.leaf 55570909680) (.leaf 55870214400))) (.node 56185169040 (.node 56103006960 (.leaf 56067192720) (.leaf 56145332880)) (.node 56258202000 (.leaf 56236031280) (.leaf 56423096730))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 57245806800 (.node 56975979060 (.node 56834640720 (.node 56695569840 (.leaf 56568592080) .empty) (.leaf 56878982160)) (.node 57085908880 (.leaf 57034177200) (.leaf 57200457600))) (.node 57499762320 (.node 57292835600 (.leaf 57284876880) (.leaf 57362825520)) (.node 57693756120 (.leaf 57566274480) (.leaf 57706689040))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 56465128720 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 55042507520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 58715456800 (.node 58164883920 (.node 58108604400 (.node 58052644650 (.leaf 57887749920) .empty) (.leaf 58120542480)) (.node 58553454960 (.leaf 58430932560) (.leaf 58605526980))) (.node 59245706520 (.node 58854191760 (.leaf 58830005520) (.leaf 59129310240)) (.node 59326288560 (.leaf 59323304040) (.leaf 59362102800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 59982882960 (.node 59682192570 (.node 59495127120 (.node 59444264880 (.leaf 59435616240) .empty) (.leaf 59517297840)) (.node 59827687920 (.leaf 59724224560) (.leaf 59954665680))) (.node 60235074900 (.node 60138078000 (.leaf 60093736560) (.leaf 60150016080)) (.node 60345004720 (.leaf 60293273040) (.leaf 60459553440))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 59404428720 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 61367700240 (.node 60952851960 (.node 60621921360 (.node 60551931440 (.leaf 60543972720) .empty) (.leaf 60758858160)) (.node 60991650720 (.leaf 60965784880) (.leaf 61311740490))) (.node 61690028400 (.node 61423979760 (.leaf 61379638320) (.leaf 61534833360)) (.node 61864622820 (.leaf 61799577840) (.leaf 62089101360))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 63213761520 (.node 62663524560 (.node 62585384400 (.node 62582399880 (.leaf 62388406080) .empty) (.leaf 62621198640)) (.node 62977234320 (.leaf 62754222960) (.leaf 63086783760))) (.node 63409111920 (.node 63352832400 (.leaf 63241978800) (.leaf 63397173840)) (.node 63811027280 (.leaf 63576873360) (.leaf 64017954000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 62113287600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 60504902640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 57732554880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 52311813840 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 40273112880 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 41 99 21882500640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (99 * (maximumGapScale / 10) : ℕ) 59362102800 =
      [0, 1396755360, 10242872640, 13036383360, 22348085760, 32590958400, 54473459040, 54473459040, 54939044160, 60526065600, 61457235840, 61922820960, 73096863840, 75424789440, 77752715040, 80546225760, 81477396000, 89857928160, 91720268640, 92185853760, 93117024000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 99 59362102800 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 41 99 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 41 99 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 41 99 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 41 99 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 41 99 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 41 99 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 41 99 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 41 99 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 41 99 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 41 99 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 41 99 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 41 99 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 41 99 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 41 99 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 41 99 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 41 99 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 41 99 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 41 99 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 41 99 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 41 99 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 41 99 20 phases = true := by
  decide +kernel

theorem exactSample_41_99 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 41 99 (by decide) 21882500640 59362102800 phases ?_ phasesBound witnessGap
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
