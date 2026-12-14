import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 397116720 (.node 58198140 (.leaf 33256080) (.leaf 232792560)) (.node 543182640 (.leaf 432329040) (.leaf 581981400))) (.node 917476560 (.node 864658080 (.leaf 843873030) (.leaf 872972100)) (.node 1163962800 (.leaf 952333200) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2095133040 (.node 1658646990 (.node 1396755360 (.leaf 1333266480) (.leaf 1629547920)) (.node 1687746060 (.leaf 1662804000) (.leaf 1714199760))) (.node 2364682320 (.node 2250328080 (.leaf 2211529320) (.leaf 2327925600)) (.node 2444321880 (.leaf 2405523120) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1230474960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3288194910 (.node 2893278960 (.node 2560718160 (.leaf 2473420950) (.leaf 2793510720)) (.node 3103900800 (.leaf 3026303280) (.leaf 3259095840))) (.node 3608284680 (.node 3449562480 (.leaf 3292351920) (.leaf 3491888400)) (.node 3802278480 (.leaf 3691424880) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4374049680 (.node 4090497840 (.node 3957473520 (.leaf 3841077240) (.leaf 4073869800)) (.node 4211429040 (.leaf 4102968870) .empty)) (.node 4655851200 (.node 4489570800 (.leaf 4423058640) (.leaf 4592362320)) (.node 4811046240 (.leaf 4696932240) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3830495760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2460949920 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5737651920 (.node 5509423920 (.node 5287716720 (.leaf 5217292080) (.leaf 5354228880)) (.node 5703417720 (.leaf 5664618960) (.leaf 5720045760))) (.node 6285399120 (.node 6052606560 (.leaf 5819814000) (.leaf 6258011760)) (.node 6440594160 (.leaf 6327725040) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7349593680 (.node 7089591600 (.node 6750984240 (.leaf 6708658320) (.leaf 6950520720)) (.node 7216569360 (.leaf 7143055920) (.leaf 7332965640))) (.node 8147739600 (.node 7682154480 (.leaf 7371764400) (.leaf 7748666640)) (.node 16528271760 (.leaf 16418722320) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6518191680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 17304246960 (.node 16993856880 (.node 16761064320 (.leaf 16699803120) (.leaf 16939082160)) (.node 17060369040 (.leaf 17052055020) (.leaf 17226649440))) (.node 17840375280 (.node 17459442000 (.leaf 17343045720) (.leaf 17692234560)) (.node 17925027120 (.leaf 17866828980) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 18709170480 (.node 18390612240 (.node 18235417200 (.leaf 18221308560) (.leaf 18257587920)) (.node 18689916960 (.leaf 18681602940) .empty)) (.node 19166587440 (.node 18972593640 (.leaf 18856197360) (.leaf 19011392400)) (.node 19488062880 (.leaf 19321782480) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 18157819680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 16661296080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4888643760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 20319464880 (.node 19956671280 (.node 19920391920 (.leaf 19787367600) (.leaf 19942562640)) (.node 20252952720 (.leaf 20020160160) (.leaf 20311150860))) (.node 20834934120 (.node 20485745280 (.leaf 20337604560) (.leaf 20718537840)) (.node 20951330400 (.leaf 20873732880) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21572110560 (.node 21238897680 (.node 21125924820 (.leaf 21117610800) (.leaf 21184122960)) (.node 21478176720 (.leaf 21416915520) (.leaf 21516683760))) (.node 21915756720 (.node 21759257520 (.leaf 21649708080) (.leaf 21766104360)) (.node 22115293200 (.leaf 21940698780) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 21099471120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23046463440 (.node 22580878320 (.node 22425683280 (.leaf 22314829680) (.leaf 22464482040)) (.node 22755472740 (.leaf 22747158720) (.leaf 22834833840))) (.node 23512048560 (.node 23279256000 (.leaf 23215767120) (.leaf 23487544080)) (.node 23545304640 (.leaf 23541147630) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24355921590 (.node 24132828720 (.node 23977633680 (.leaf 23596700400) (.leaf 24094029960)) (.node 24326822520 (.leaf 24210426240) .empty)) (.node 24775779600 (.node 24443218800 (.leaf 24385020660) (.leaf 24676011360)) (.node 24986401440 (.leaf 24908803920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23570246700 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22279617360 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25839974160 (.node 25573925520 (.node 25174852560 (.leaf 25170695550) (.leaf 25374389040)) (.node 25712996400 (.leaf 25684779120) (.leaf 25723577880))) (.node 26059073040 (.node 25972998480 (.leaf 25956370440) (.leaf 25985469510)) (.node 26256550320 (.leaf 26093929680) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26800243470 (.node 26579432880 (.node 26474862960 (.leaf 26372071440) (.leaf 26538351840)) (.node 26771144400 (.leaf 26615949360) .empty)) (.node 27236729520 (.node 27099792720 (.leaf 26804400480) (.leaf 27170217360)) (.node 27547119600 (.leaf 27391924560) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26305559280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 28265917680 (.node 27935107200 (.node 27620152560 (.leaf 27602546400) (.leaf 27702314640)) (.node 28167899760 (.leaf 28034875440) (.leaf 28210225680))) (.node 28633484880 (.node 28400692320 (.leaf 28323094800) (.leaf 28591158960)) (.node 28972092240 (.leaf 28833021360) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30030240240 (.node 29353025520 (.node 29232094320 (.leaf 29215466280) (.leaf 29254265040)) (.node 29631167280 (.leaf 29564655120) .empty)) (.node 30845014200 (.node 30495825360 (.leaf 30429313200) (.leaf 30806215440)) (.node 31034923920 (.leaf 30961410480) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29099070000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27585918360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25141596480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 19496376900 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 31919968080 (.node 31469321520 (.node 31399608240 (.leaf 31227459120) (.leaf 31426995600)) (.node 31850254800 (.leaf 31659788160) (.leaf 31892580720))) (.node 32457934080 (.node 32358165840 (.leaf 32125373280) (.leaf 32440327920)) (.node 32513360880 (.leaf 32474562120) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 33688409040 (.node 33044291280 (.node 32890263120 (.leaf 32823750960) (.leaf 32960687760)) (.node 33366933600 (.leaf 33289336080) (.leaf 33522128640))) (.node 34087482000 (.node 33966550800 (.leaf 33754921200) (.leaf 34065311280)) (.node 34220506320 (.leaf 34104110040) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 32668555920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 35151676560 (.node 34885627920 (.node 34686091440 (.leaf 34486554960) (.leaf 34728417360)) (.node 34918884000 (.leaf 34889784930) (.leaf 35074079040))) (.node 35704558890 (.node 35384469120 (.leaf 35284700880) (.leaf 35617261680)) (.node 35733657960 (.leaf 35717029920) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 36515175840 (.node 35966450520 (.node 35850054240 (.leaf 35813297520) (.leaf 35927651760)) (.node 36463780080 (.leaf 36082846800) .empty)) (.node 36740143440 (.node 36548431920 (.leaf 36519332850) (.leaf 36703626960)) (.node 36844713360 (.leaf 36781224480) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 35772456720 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 34347484080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 37595998440 (.node 37305007740 (.node 37225646640 (.leaf 37014017040) (.leaf 37260503280)) (.node 37363205880 (.leaf 37334106810) (.leaf 37479602160))) (.node 37780863120 (.node 37634797200 (.leaf 37606579920) (.leaf 37745650800)) (.node 37945187280 (.leaf 37822664880) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 38643564960 (.node 38301222960 (.node 38148880770 (.leaf 38144723760) (.leaf 38177979840)) (.node 38543796720 (.leaf 38410772400) .empty)) (.node 39109150080 (.node 38934555660 (.leaf 38876357520) (.leaf 38942869680)) (.node 39225546360 (.leaf 39186747600) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 38119781700 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 40117917840 (.node 39807527760 (.node 39749329620 (.leaf 39722875920) (.leaf 39774271680)) (.node 40040320320 (.leaf 39923924040) (.leaf 40103809200))) (.node 40572417600 (.node 40273112880 (.leaf 40140088560) (.leaf 40564103580)) (.node 40738698000 (.leaf 40591671120) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 41669868240 (.node 41204283120 (.node 41004746640 (.leaf 40893893040) (.leaf 41049088080)) (.node 41378877540 (.leaf 41370563520) .empty)) (.node 42080678640 (.node 41802892560 (.leaf 41747465760) (.leaf 41902660800)) (.node 42193651500 (.leaf 42135453360) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 40855094280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 39341942640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 36947504880 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 43000111440 (.node 42717434760 (.node 42368245920 (.leaf 42220105200) (.leaf 42601038480)) (.node 42833831040 (.leaf 42756233520) (.leaf 42981971760))) (.node 43299416160 (.node 43066623600 (.leaf 43008425460) (.leaf 43121398320)) (.node 43454611200 (.leaf 43399184400) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 44463378960 (.node 44152988880 (.node 43823199420 (.leaf 43641758160) (.leaf 43997793840)) (.node 44308183920 (.leaf 44197330320) (.leaf 44346982680))) (.node 44928964080 (.node 44637973380 (.leaf 44629659360) (.leaf 44717334480)) (.node 45161756640 (.leaf 45098267760) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 43532208720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 46092926880 (.node 45479201040 (.node 45427805280 (.leaf 45394549200) (.leaf 45452747340)) (.node 45976530600 (.leaf 45860134320) (.leaf 46015329360))) (.node 46325719440 (.node 46259207280 (.leaf 46238422230) (.leaf 46267521300)) (.node 46658280240 (.leaf 46558512000) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 47421213840 (.node 47082295260 (.node 47053196190 (.leaf 47024097120) (.leaf 47057353200)) (.node 47379412080 (.leaf 47256889680) .empty)) (.node 47606078520 (.node 47567279760 (.leaf 47456426160) (.leaf 47595497040)) (.node 47838871080 (.leaf 47722474800) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 46791304560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 45370044720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 48461933520 (.node 48188059920 (.node 47941573680 (.leaf 47867970150) (.leaf 47976430320)) (.node 48357363600 (.leaf 48254572080) (.leaf 48420852480))) (.node 48686901120 (.node 48653645040 (.leaf 48498450000) (.leaf 48682744110)) (.node 49002833880 (.leaf 48982293360) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 49584815280 (.node 49468419000 (.node 49274425200 (.leaf 49235626440) (.leaf 49429620240)) (.node 49497518070 (.leaf 49485047040) .empty)) (.node 50148418320 (.node 49917376080 (.leaf 49817607840) (.leaf 50050400400)) (.node 50283192960 (.leaf 50205595440) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 49119230160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 51235526160 (.node 50981570640 (.node 50715522000 (.leaf 50515985520) (.leaf 50854592880)) (.node 51114594960 (.leaf 51097966920) (.leaf 51136765680))) (.node 51835143360 (.node 51513667920 (.leaf 51447155760) (.leaf 51679948320)) (.node 52157785680 (.leaf 51912740880) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 52970888880 (.node 52744142880 (.node 52688716080 (.leaf 52378326000) (.leaf 52727514840)) (.node 52843911120 (.leaf 52761749040) .empty)) (.node 53309496240 (.node 53109959760 (.leaf 53076703680) (.leaf 53282108880)) (.node 53542288800 (.leaf 53351822160) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 52311813840 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 50473659600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 47855499120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 42201965520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31088388240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 39 47 20951330400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (47 * (maximumGapScale / 10) : ℕ) 53542288800 =
      [0, 0, 3491888400, 3491888400, 4655851200, 11174042880, 11174042880, 13269175920, 13269175920, 26305559280, 26305559280, 30728617920, 30728617920, 51679948320, 51679948320, 64716331680, 64716331680, 84503699280, 84503699280, 87762795120, 87762795120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 47 53542288800 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 39 47 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 39 47 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 39 47 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 39 47 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 39 47 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 39 47 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 39 47 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 39 47 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 39 47 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 39 47 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 39 47 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 39 47 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 39 47 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 39 47 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 39 47 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 39 47 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 39 47 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 39 47 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 39 47 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 39 47 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 39 47 20 phases = true := by
  decide +kernel

theorem exactSample_39_47 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((47 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 39 47 (by decide) 20951330400 53542288800 phases ?_ phasesBound witnessGap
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
