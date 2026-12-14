import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1097450640 (.node 594914320 (.node 387987600 (.node 232792560 (.leaf 77597520) .empty) (.leaf 552882330)) (.node 698377680 (.leaf 662563440) (.leaf 853572720))) (.node 1454953500 (.node 1248614640 (.node 1112231120 (.leaf 1105764660) .empty) (.leaf 1375592400)) (.node 1707145440 (.leaf 1463267520) (.leaf 1808619120))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3336693360 (.node 2954674800 (.node 2451168720 (.node 2361181680 (.leaf 2327925600) .empty) (.leaf 2909907000)) (.node 3092815440 (.leaf 3026303280) (.leaf 3148825680))) (.node 3854010160 (.node 3595351760 (.leaf 3491888400) (.leaf 3647083440)) (.node 4112668560 (.leaf 3957473520) (.leaf 4286121840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2224462240 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5266931670 (.node 4714049340 (.node 4507710480 (.node 4380732720 (.leaf 4364860500) .empty) (.leaf 4634688240)) (.node 4966241280 (.leaf 4722363360) (.leaf 5067714960))) (.node 6169002840 (.node 5620277520 (.leaf 5587021440) (.leaf 5710264560)) (.node 6285399120 (.leaf 6213770640) (.leaf 6351911280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7545217680 (.node 7083545040 (.node 6854447600 (.node 6750984240 (.leaf 6595789200) .empty) (.leaf 6906179280)) (.node 7216569360 (.leaf 7113106000) (.leaf 7371764400))) (.node 7766806320 (.node 7623956340 (.leaf 7615642320) (.leaf 7639828560)) (.node 7914947040 (.leaf 7893784080) (.leaf 7981459200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6407921520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4356546480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9544494960 (.node 8879373360 (.node 8526027510 (.node 8347276080 (.leaf 8326810800) .empty) (.leaf 8846117280)) (.node 9428098680 (.leaf 9078909840) (.leaf 9472866480))) (.node 10165275120 (.node 10010080080 (.node 9854885040 (.leaf 9611007120) .empty) (.leaf 10113543440)) (.node 10372201840 (.leaf 10342640880) (.leaf 10475665200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11484432960 (.node 10898924400 (.node 10804313520 (.node 10630860240 (.leaf 10622692080) .empty) (.leaf 10883052180)) (.node 11174042880 (.leaf 11025902160) (.leaf 11240555040))) (.node 12105213120 (.node 11606371920 (.leaf 11585906640) (.leaf 11785123350)) (.node 12596664080 (.leaf 12338005680) (.leaf 12639266640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10618922160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13631297680 (.node 13269175920 (.node 12870102960 (.node 12803590800 (.leaf 12731962320) .empty) (.leaf 13113980880)) (.node 13540767240 (.leaf 13424370960) (.leaf 13601736720))) (.node 13889956080 (.node 13878018000 (.leaf 13734761040) (.leaf 13881787920)) (.node 14142148020 (.leaf 14063409360) (.leaf 14158020240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15946290360 (.node 15044219190 (.node 14743528800 (.node 14499650880 (.leaf 14433138720) .empty) (.leaf 14865467760)) (.node 15855759920 (.leaf 15597101520) (.leaf 15898362480))) (.node 16373076720 (.node 16062686640 (.leaf 15991058160) (.leaf 16129198800)) (.node 16799863080 (.leaf 16528271760) (.leaf 16860832560))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14284998000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12687194520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8225337120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17758746720 (.node 17401243860 (.node 17137113840 (.node 17110253160 (.leaf 16993856880) .empty) (.leaf 17290138320)) (.node 17544093840 (.leaf 17417116080) (.leaf 17692234560))) (.node 18490380480 (.node 18124563600 (.node 18096558480 (.leaf 18002624640) .empty) (.leaf 18303315030)) (.node 19114855760 (.leaf 18856197360) (.leaf 19157458320))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20252952720 (.node 19632172560 (.node 19373514160 (.node 19321782480 (.leaf 19250154000) .empty) (.leaf 19388294640)) (.node 20058958920 (.leaf 19787367600) (.leaf 20119928400))) (.node 20676211920 (.node 20549234160 (.leaf 20396209680) (.leaf 20660339700)) (.node 20951330400 (.leaf 20803189680) (.leaf 20992411440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19205386200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22509249840 (.node 22115293200 (.node 21542265360 (.node 21383659440 (.leaf 21355654320) .empty) (.leaf 21749476320)) (.node 22416554160 (.leaf 22373951600) (.leaf 22464482040))) (.node 22891268400 (.node 22632610000 (.leaf 22580878320) (.leaf 22647390480)) (.node 23046463440 (.leaf 23017364370) (.leaf 23318054760))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24801361200 (.node 24210426240 (.node 23919435540 (.node 23808330000 (.leaf 23655305520) .empty) (.leaf 23935307760)) (.node 24520816320 (.leaf 24251507280) (.leaf 24642755280))) (.node 25570424880 (.node 25374389040 (.leaf 25008572160) (.leaf 25529584080)) (.node 25723577880 (.leaf 25633047440) (.leaf 25839974160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23379024240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21261720480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27178531380 (.node 26577150600 (.node 26276460210 (.node 26150364240 (.leaf 25906486320) .empty) (.leaf 26305559280)) (.node 26914401360 (.leaf 26638120080) (.leaf 27067425840))) (.node 27469522080 (.node 27262595360 (.leaf 27194403600) (.leaf 27369753840)) (.node 27779912160 (.leaf 27510603120) (.leaf 27901851120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29099070000 (.node 28788679920 (.node 28374826480 (.node 28267668000 (.leaf 28167899760) .empty) (.leaf 28633484880)) (.node 28892143280 (.leaf 28829520720) (.leaf 28982673720))) (.node 29535556050 (.node 29345556240 (.leaf 29165582160) (.leaf 29409460080)) (.node 29897215920 (.leaf 29836246440) (.leaf 30173497200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28060457040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31310599320 (.node 30628849680 (.node 30453499440 (.node 30437627220 (.leaf 30326521680) .empty) (.leaf 30521691200)) (.node 30769698960 (.leaf 30728617920) (.leaf 31039008000))) (.node 31633922320 (.node 31426995600 (.leaf 31319552880) (.leaf 31526763840)) (.node 32047775760 (.leaf 31892580720) (.leaf 32151239120))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33458639760 (.node 33044291280 (.node 32668555920 (.node 32604652080 (.leaf 32465608560) .empty) (.leaf 32794651890)) (.node 33156311760 (.leaf 33095342280) (.leaf 33432593040))) (.node 33780787040 (.node 33696723060 (.leaf 33585617520) (.leaf 33712595280)) (.node 33987713760 (.leaf 33887945520) (.leaf 34298103840))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32358165840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30199543920 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25891705840 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16890393520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35617261680 (.node 34996481520 (.node 34785859680 (.node 34686091440 (.leaf 34578648720) .empty) (.leaf 34893018160)) (.node 35306871600 (.leaf 35151676560) (.leaf 35410334960))) (.node 36303387120 (.node 35927651760 (.node 35863747920 (.leaf 35724704400) .empty) (.leaf 36053747730)) (.node 36354438120 (.leaf 36315639360) (.leaf 36415407600))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37698701040 (.node 37208010840 (.node 36955818900 (.node 36844713360 (.leaf 36717735600) .empty) (.leaf 37147041360)) (.node 37557199680 (.leaf 37246809600) (.leaf 37634797200))) (.node 38152114000 (.node 37945187280 (.leaf 37837744560) (.leaf 38044955520)) (.node 38410772400 (.leaf 38255577360) (.leaf 76987825200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36606630060 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 78373495200 (.node 77752715040 (.node 77629471920 (.node 77170733640 (.leaf 77125965840) .empty) (.leaf 77719458960)) (.node 77887489680 (.leaf 77856178400) (.leaf 78272021520))) (.node 78705048240 (.node 78617373120 (.leaf 78451092720) (.leaf 78625687140)) (.node 78916677840 (.leaf 78832026000) (.leaf 78968409520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 79847848080 (.node 79464425040 (.node 79382262960 (.node 79349006880 (.leaf 79227067920) .empty) (.leaf 79418077200)) (.node 79527758310 (.leaf 79485726320) (.leaf 79692653040))) (.node 80429829480 (.node 80080640640 (.leaf 80003043120) (.leaf 80246921040)) (.node 80978554800 (.leaf 80888567760) (.leaf 81011810880))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 78983190000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 77054337360 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 82175773680 (.node 81837166320 (.node 81632591040 (.node 81531117360 (.leaf 81146585520) .empty) (.leaf 81710188560)) (.node 81964144080 (.leaf 81884782980) (.leaf 82091121840))) (.node 82608102720 (.node 82330968720 (.node 82242285840 (.leaf 82227505360) .empty) (.leaf 82486163760)) (.node 82677173040 (.leaf 82641358800) (.leaf 82723520880))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 84542498040 (.node 83506016880 (.node 83262138960 (.node 83106943920 (.leaf 82786854150) .empty) (.leaf 83339736480)) (.node 84237650640 (.leaf 83688925320) (.leaf 84270906720))) (.node 85096262160 (.node 84891686880 (.leaf 84790213200) (.leaf 84969284400)) (.node 85223239920 (.leaf 85143878820) (.leaf 85350217680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 82744822160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 85982616720 (.node 85745259600 (.node 85501381680 (.node 85486601200 (.leaf 85434869520) .empty) (.leaf 85590064560)) (.node 85900454640 (.leaf 85867198560) (.leaf 85936268880))) (.node 86598832320 (.node 86045949990 (.leaf 86003918000) (.leaf 86521234800)) (.node 86948021160 (.leaf 86765112720) (.leaf 87082324560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 88482335760 (.node 88111983960 (.node 87817569840 (.node 87801593880 (.leaf 87530002560) .empty) (.leaf 88049309040)) (.node 88355358000 (.leaf 88228380240) (.leaf 88402974660))) (.node 88760477520 (.node 88693965360 (.leaf 88620451920) (.leaf 88745697040)) (.node 89004355440 (.leaf 88849160400) (.leaf 89126294400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 87496746480 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 85361356080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 81115274240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 90207117000 (.node 89492111280 (.node 89263013840 (.node 89241712560 (.leaf 89195364720) .empty) (.leaf 89305045830)) (.node 89857928160 (.leaf 89780330640) (.leaf 90024208560))) (.node 91060689720 (.node 90755842320 (.node 90375244960 (.leaf 90341420400) .empty) (.leaf 90789098400)) (.node 91487476080 (.leaf 91076665680) (.leaf 91614453840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 92454460560 (.node 92108256240 (.node 91953061200 (.node 91797866160 (.leaf 91741431600) .empty) (.leaf 92004792880)) (.node 92385390240 (.leaf 92263451280) (.leaf 92418646320))) (.node 93117024000 (.node 92751207120 (.leaf 92522109680) (.leaf 92835222480)) (.node 93600516240 (.leaf 93466212840) (.leaf 93634340800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 91662070500 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 95056962000 (.node 94746571920 (.node 94319785560 (.node 94048194240 (.leaf 94019095170) .empty) (.leaf 94335761520)) (.node 94921166340 (.leaf 94873549680) (.leaf 95000527440))) (.node 95522547120 (.node 95263888720 (.leaf 95212157040) (.leaf 95367352080)) (.node 95677742160 (.leaf 95644486080) (.leaf 95713556400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 97278191010 (.node 96725308680 (.node 96170714640 (.node 96094318320 (.leaf 96010302960) .empty) (.leaf 96376119840)) (.node 96893436640 (.leaf 96859612080) (.leaf 97274034000))) (.node 98005667760 (.node 97578881400 (.leaf 97307290080) (.leaf 97594857360)) (.node 98180262180 (.leaf 98132645520) (.leaf 98259623280))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 95781205520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 94014938160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 99269398800 (.node 98781642960 (.node 98522984560 (.node 98471252880 (.leaf 98316057840) .empty) (.leaf 98626447920)) (.node 98936838000 (.leaf 98903581920) (.leaf 98972652240))) (.node 100118707920 (.node 99635215680 (.leaf 99429810480) (.leaf 99984404520)) (.node 100533129840 (.leaf 100309088880) (.leaf 100537286850))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 102195933840 (.node 101575153680 (.node 101439358020 (.node 101391741360 (.leaf 101264763600) .empty) (.leaf 101523422000)) (.node 101782080400 (.leaf 101730348720) (.leaf 102040738800))) (.node 102894311520 (.node 102528494640 (.leaf 102312330120) (.leaf 102688906320)) (.node 103568184720 (.leaf 103377803760) (.leaf 103792225680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 100837977240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 105299834640 (.node 104782517840 (.node 104650837200 (.node 104523859440 (.leaf 104097073080) .empty) (.leaf 104698453860)) (.node 104989444560 (.leaf 104834249520) (.leaf 105041176240))) (.node 106153407360 (.node 105787590480 (.leaf 105455029680) (.leaf 105948002160)) (.node 107051321520 (.leaf 106636899600) (.leaf 107055478530))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 108209741640 (.node 107782955280 (.node 107608360860 (.node 107356168920 (.leaf 107317370160) .empty) (.leaf 107655977520)) (.node 107957549700 (.leaf 107909933040) (.leaf 108093345360))) (.node 108558930480 (.node 108300272080 (.leaf 108248540400) (.leaf 108514589040)) (.node 109046686320 (.leaf 108929010960) (.leaf 109412503200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 107265638480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 103796382690 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 98264326160 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 89159550480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34375701360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 7 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 28633484880 =
      [0, 1396755360, 3724680960, 3724680960, 36315639360, 36315639360, 41437075680, 53542288800, 53542288800, 55870214400, 55870214400, 62388406080, 78218300160, 92651438880, 92651438880, 100100800800, 111740428800, 118724205600, 118724205600, 131760588960, 131760588960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 7 28633484880 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 7 20 phases = true := by
  decide +kernel

theorem exactSample_61_7 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 7 (by decide) 32590958400 28633484880 phases ?_ phasesBound witnessGap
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
