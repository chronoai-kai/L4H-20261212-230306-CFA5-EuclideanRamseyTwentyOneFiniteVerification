import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 665121600 (.node 387987600 (.node 166280400 (.leaf 0) (.leaf 232792560)) (.node 551350800 (.leaf 465585120) (.leaf 626749200))) (.node 872972100 (.node 775975200 (.leaf 698377680) (.leaf 805820400)) (.node 1163962800 (.leaf 952333200) (.leaf 1309458150))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 1939938000 (.node 1798851600 (.leaf 1745944200) (.leaf 1829084400)) (.node 2327925600 (.leaf 2161645200) (.leaf 2494206000))) (.node 2954674800 (.node 2793510720 (.leaf 2715913200) (.leaf 2879276400)) (.node 3103900800 (.leaf 3026303280) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4126777200 (.node 3637383750 (.node 3280258800 (.leaf 3200897700) (.leaf 3491888400)) (.node 3957473520 (.leaf 3658168800) (.leaf 4073869800))) (.node 4655851200 (.node 4267863600 (.leaf 4157010000) (.leaf 4489570800)) (.node 4888643760 (.leaf 4822131600) (.leaf 5103529200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6285399120 (.node 5528823300 (.node 5354228880 (.leaf 5282600400) (.leaf 5431826400)) (.node 5819814000 (.leaf 5608184400) (.leaf 5986094400))) (.node 6595789200 (.node 6454702800 (.leaf 6401795400) (.leaf 6484935600)) (.node 6799993200 (.leaf 6750984240) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5121436320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3133746000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7610526000 (.node 7274767500 (.node 7150057200 (.leaf 6983776800) (.leaf 7216569360)) (.node 7431454800 (.leaf 7371764400) (.leaf 7449361920))) (.node 8314020000 (.node 7936110000 (.leaf 7682154480) (.leaf 8147739600)) (.node 8729721000 (.leaf 8613324720) (.leaf 8782628400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9477982800 (.node 9145422000 (.node 9078909840 (.leaf 8923714800) (.leaf 9127918800)) (.node 9311702400 (.leaf 9166207050) (.leaf 9417517200))) (.node 9759380400 (.node 9602693100 (.leaf 9544494960) (.leaf 9699690000)) (.node 9938451600 (.leaf 9777287520) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8812861200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11494132650 (.node 10941250320 (.node 10475665200 (.leaf 10264035600) (.leaf 10641945600)) (.node 11251640400 (.leaf 11057646600) (.leaf 11406835440))) (.node 11872420560 (.node 11745442800 (.leaf 11639628000) (.leaf 11805908400)) (.node 12027615600 (.leaf 11930618700) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12803590800 (.node 12338005680 (.node 12138469200 (.leaf 12105213120) (.leaf 12266377200)) (.node 12570798240 (.leaf 12471030000) (.leaf 12591961200))) (.node 13385572200 (.node 13048635600 (.leaf 12969871200) (.leaf 13269175920)) (.node 13734761040 (.leaf 13579566000) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12087306000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10010080080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6817496400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14466394800 (.node 14200346160 (.node 14073368400 (.leaf 13967553600) (.leaf 14133834000)) (.node 14258544300 (.leaf 14236160400) (.leaf 14415231600))) (.node 14919886800 (.node 14798955600 (.leaf 14665931280) (.leaf 14898723840)) (.node 15297796800 (.leaf 15131516400) (.leaf 15376561200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16564086000 (.node 16149983850 (.node 15907491600 (.leaf 15713497800) (.leaf 16062686640)) (.node 16401294000 (.leaf 16295479200) (.leaf 16461759600))) (.node 16794320400 (.node 16683466800 (.leaf 16586469900) (.leaf 16743157200)) (.node 16993856880 (.leaf 16877460600) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15597101520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18390612240 (.node 17625722400 (.node 17247812400 (.leaf 17226649440) (.leaf 17459442000)) (.node 18041423400 (.leaf 17925027120) (.leaf 18274215960))) (.node 18789685200 (.node 18623404800 (.leaf 18477909450) (.leaf 18729219600)) (.node 18914395500 (.leaf 18892011600) (.leaf 19011392400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 19787367600 (.node 19321782480 (.node 19205386200 (.leaf 19122246000) (.leaf 19297278000)) (.node 19554575040 (.leaf 19454806800) (.leaf 19575738000))) (.node 20618769600 (.node 20369349000 (.leaf 20210626800) (.leaf 20563342800)) (.node 20951330400 (.leaf 20718537840) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19071082800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17126881200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21625203600 (.node 21339318000 (.node 21219937200 (.leaf 21117610800) (.leaf 21242321100)) (.node 21450171600 (.leaf 21399008400) (.leaf 21533311800))) (.node 22115293200 (.node 21782732400 (.leaf 21649708080) (.leaf 21882500640)) (.node 22697274600 (.leaf 22538552400) (.leaf 22891268400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23667243600 (.node 23385070800 (.node 23279256000 (.leaf 23046463440) (.leaf 23368791600)) (.node 23547862800 (.leaf 23445536400) (.leaf 23570246700))) (.node 24006732750 (.node 23861237400 (.leaf 23778097200) (.leaf 23977633680)) (.node 24210426240 (.leaf 24110658000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22946695200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 25696717200 (.node 25274620800 (.node 25025200200 (.leaf 24866478000) (.leaf 25219194000)) (.node 25545920400 (.leaf 25374389040) (.leaf 25607181600))) (.node 25898172300 (.node 25773462000 (.leaf 25712996400) (.leaf 25875788400)) (.node 26106022800 (.leaf 25995169200) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 27602546400 (.node 26538351840 (.node 26334658350 (.leaf 26305559280) (.leaf 26438583600)) (.node 27159132000 (.leaf 26771144400) (.leaf 27194403600))) (.node 28024642800 (.node 27873846000 (.leaf 27702314640) (.leaf 27935107200)) (.node 28203714000 (.leaf 28040922000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 26189163000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 24443218800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21057145200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13822058250 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 29431630800 (.node 28662583950 (.node 28517088600 (.leaf 28323094800) (.leaf 28633484880)) (.node 28866277440 (.leaf 28766509200) (.leaf 29099070000))) (.node 29930472000 (.node 29522329200 (.leaf 29487057600) (.leaf 29875045200)) (.node 30146636520 (.leaf 30030240240) (.leaf 30263032800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 30990509550 (.node 30554023500 (.node 30495825360 (.leaf 30368847600) (.leaf 30531639600)) (.node 30845014200 (.leaf 30651020400) (.leaf 30961410480))) (.node 31426995600 (.node 31094434800 (.leaf 31003736400) (.leaf 31194203040)) (.node 31794562800 (.leaf 31759556400) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 30352568400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 32823750960 (.node 32358165840 (.node 32202970800 (.leaf 31850254800) (.leaf 32258397600)) (.node 32590958400 (.leaf 32501422800) (.leaf 32680494000))) (.node 33289336080 (.node 32978946000 (.leaf 32881949100) (.leaf 33172939800)) (.node 33331662000 (.leaf 33318435150) (.leaf 33422360400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 34686091440 (.node 34178180400 (.node 34087482000 (.leaf 33754921200) (.leaf 34122488400)) (.node 34530896400 (.leaf 34220506320) (.leaf 34586323200))) (.node 35209874700 (.node 35008419600 (.leaf 34829348400) (.leaf 35151676560)) (.node 35500865400 (.leaf 35306871600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 33522128640 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 31814983200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 72694767600 (.node 36082846800 (.node 35750286000 (.leaf 35659587600) (.leaf 35850054240)) (.node 72553681200 (.leaf 72331974000) (.leaf 72664534800))) (.node 73329656400 (.node 72864071280 (.leaf 72747675000) (.leaf 73184161050)) (.node 73620647100 (.leaf 73541286000) (.leaf 73687798800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 74493619200 (.node 74105631600 (.node 73866870000 (.leaf 73828497600) (.leaf 74028034080)) (.node 74260826640 (.leaf 74176174800) (.leaf 74327338800))) (.node 75022693200 (.node 74881606800 (.leaf 74659899600) (.leaf 74992460400)) (.node 75191996880 (.leaf 75075600600) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 73795241520 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 76239563400 (.node 76015724400 (.node 75657582000 (.leaf 75535059600) (.leaf 75948572700)) (.node 76156423200 (.leaf 76123167120) (.leaf 76194795600))) (.node 76588752240 (.node 76433557200 (.leaf 76355959680) (.leaf 76504100400)) (.node 76821544800 (.leaf 76655264400) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 77862985200 (.node 77403526200 (.node 77320386000 (.leaf 77209532400) (.leaf 77350618800)) (.node 77636318760 (.leaf 77519922480) (.leaf 77840012250))) (.node 78343650000 (.node 78164578800 (.leaf 77985507600) (.leaf 78276498300)) (.node 78484348800 (.leaf 78451092720) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 76987825200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 75512086650 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 35617261680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 79678544400 (.node 78916677840 (.node 78761482800 (.leaf 78683885280) (.leaf 78832026000)) (.node 79537458000 (.leaf 79149470400) (.leaf 79648311600))) (.node 79980872400 (.node 79847848080 (.leaf 79731451800) (.leaf 79925445600)) (.node 80492504400 (.leaf 80313433200) (.leaf 80604423900))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 81477396000 (.node 81011810880 (.node 80812274400 (.leaf 80779018320) (.leaf 80895414600)) (.node 81159951600 (.leaf 81089408400) (.leaf 81244603440))) (.node 81976237200 (.node 81783702000 (.leaf 81710188560) (.leaf 81865383600)) (.node 82059377400 (.leaf 82006470000) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 80671575600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 83140200000 (.node 82820430000 (.node 82308798000 (.leaf 82253371200) (.leaf 82641358800)) (.node 82999501200 (.leaf 82932349500) (.leaf 83106943920))) (.node 83417334000 (.node 83339736480 (.leaf 83223340200) (.leaf 83368835550)) (.node 83572529040 (.leaf 83487877200) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 84636723600 (.node 84334395600 (.node 84111627600 (.leaf 84038114160) (.leaf 84304162800)) (.node 84503699280 (.leaf 84387303000) (.leaf 84581296800))) (.node 85327426800 (.node 85148355600 (.leaf 84969284400) (.leaf 85260275100)) (.node 85468125600 (.leaf 85434869520) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 83805321600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 82175773680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 86632088400 (.node 85900454640 (.node 85745259600 (.leaf 85696761150) (.leaf 85815802800)) (.node 86366039760 (.leaf 86133247200) (.leaf 86521234800))) (.node 87476281200 (.node 86964649200 (.leaf 86831624880) (.leaf 87297210000)) (.node 87879191400 (.leaf 87588200700) (.leaf 88024686750))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89159550480 (.node 88461172800 (.node 88143728400 (.leaf 88073185200) (.leaf 88228380240)) (.node 88849160400 (.leaf 88693965360) (.leaf 88960014000))) (.node 89804206800 (.node 89508739320 (.leaf 89292574800) (.leaf 89625135600)) (.node 90207117000 (.leaf 89916126300) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 88032344400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 91287939600 (.node 90556305840 (.node 90401110800 (.leaf 90360270000) (.leaf 90471654000)) (.node 91021890960 (.leaf 90789098400) (.leaf 91177086000))) (.node 92244051900 (.node 91953061200 (.leaf 91620500400) (.leaf 92132132400)) (.node 92680537950 (.leaf 92535042600) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 94460058000 (.node 93349816560 (.node 92884231440 (.leaf 92799579600) (.leaf 93117024000)) (.node 93948426000 (.leaf 93615865200) (.leaf 94280986800))) (.node 95127505200 (.node 94862968200 (.leaf 94571977500) (.leaf 95056962000)) (.node 95444949600 (.leaf 95212157040) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 92729036400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90352612350 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 85551265800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 78567489000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28226097900 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 51 5 27935107200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (51 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 29099070000 =
      [0, 0, 0, 13967553600, 13967553600, 18623404800, 20951330400, 20951330400, 20951330400, 48886437600, 48886437600, 55870214400, 62853991200, 67509842400, 67509842400, 76821544800, 76821544800, 88461172800, 95444949600, 95444949600, 102428726400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 51 5 29099070000 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 51 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 51 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 51 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 51 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 51 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 51 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 51 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 51 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 51 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 51 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 51 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 51 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 51 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 51 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 51 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 51 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 51 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 51 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 51 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 51 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 51 5 20 phases = true := by
  decide +kernel

theorem exactSample_51_5 :
    ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 51 5 (by decide) 27935107200 29099070000 phases ?_ phasesBound witnessGap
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
