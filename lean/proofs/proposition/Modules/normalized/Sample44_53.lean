import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 853572720 (.node 561440880 (.node 232792560 (.leaf 133024320) (.leaf 387987600)) (.node 750109360 (.leaf 565353360) (.leaf 775975200))) (.node 1130706720 (.node 931170240 (.leaf 913263120) (.leaf 1047566520)) (.node 1163962800 (.leaf 1136575440) (.leaf 1396755360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2095133040 (.node 1939938000 (.node 1707145440 (.leaf 1629547920) (.leaf 1862340480)) (.node 1978736760 (.leaf 1951876080) (.leaf 1995364800))) (.node 2767644880 (.node 2638315680 (.leaf 2560718160) (.leaf 2664181520)) (.node 2793510720 (.leaf 2781258480) (.leaf 2860022880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1430011440 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3724680960 (.node 3425376240 (.node 3026303280 (.leaf 2990489040) (.leaf 3259095840)) (.node 3569485920 (.leaf 3491888400) (.leaf 3621217600))) (.node 4029102000 (.node 3857705280 (.leaf 3841077240) (.leaf 3957473520)) (.node 4290034320 (.leaf 4190266080) (.leaf 4423058640))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5067714960 (.node 4722363360 (.node 4578253680 (.leaf 4500656160) (.leaf 4655851200)) (.node 4888643760 (.leaf 4772247480) (.leaf 5060175120))) (.node 5431826400 (.node 5154692400 (.leaf 5121436320) (.leaf 5354228880)) (.node 5535289760 (.leaf 5436390960) (.leaf 5587021440))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4474790320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2909907000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6584703840 (.node 6130204080 (.node 6011525520 (.leaf 5676557040) (.leaf 6019350480)) (.node 6492325840 (.leaf 6388862480) (.leaf 6518191680))) (.node 6750984240 (.node 6595789200 (.leaf 6586660080) (.leaf 6715170000)) (.node 7161794640 (.leaf 6983776800) (.leaf 7216569360))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8302934640 (.node 7753782960 (.node 7449361920 (.leaf 7397630240) (.leaf 7682154480)) (.node 8147739600 (.leaf 8014715280) (.leaf 8172244080))) (.node 8768519760 (.node 8406398000 (.leaf 8380532160) (.leaf 8447044320)) (.node 8846117280 (.leaf 8792395920) (.leaf 8879373360))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7294166880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 19212233040 (.node 18856197360 (.node 18748754640 (.leaf 18637098480) (.leaf 18778599840)) (.node 18954215280 (.leaf 18922709520) (.leaf 19088989920))) (.node 19683904240 (.node 19355038560 (.leaf 19321782480) (.leaf 19554575040)) (.node 19787367600 (.leaf 19709770080) (.leaf 20020160160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 21184122960 (.node 20718537840 (.node 20652025680 (.leaf 20640940320) (.leaf 20692672000)) (.node 20825980560 (.leaf 20796135360) (.leaf 20873732880))) (.node 21434822640 (.node 21233131920 (.leaf 21217379040) (.leaf 21416915520)) (.node 21572110560 (.leaf 21494513040) (.leaf 21597976400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 20252952720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9311702400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5664618960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 22606744160 (.node 22425683280 (.node 22082037120 (.leaf 21882500640) (.leaf 22115293200)) (.node 22503280800 (.leaf 22473435600) (.leaf 22580878320))) (.node 23079719520 (.node 22658475840 (.leaf 22647390480) (.leaf 23046463440)) (.node 23512048560 (.leaf 23279256000) (.leaf 23589646080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 24469084640 (.node 24087183120 (.node 23944377600 (.leaf 23744841120) (.leaf 23977633680)) (.node 24365621280 (.leaf 24345200880) (.leaf 24376706640))) (.node 24676011360 (.node 24550661520 (.leaf 24520816320) (.leaf 24662317680)) (.node 24908803920 (.leaf 24809035680) (.leaf 25063998960))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 23615511920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 25839974160 (.node 25529584080 (.node 25426120720 (.leaf 25241364720) (.leaf 25451986560)) (.node 25607181600 (.leaf 25589274480) (.leaf 25806718080))) (.node 26383156800 (.node 26150364240 (.leaf 26072766720) (.leaf 26305559280)) (.node 26615949360 (.leaf 26538351840) (.leaf 26624117520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27585918360 (.node 27236729520 (.node 26671376160 (.leaf 26654748120) (.leaf 26771144400)) (.node 27340192880 (.leaf 27314327040) (.leaf 27469522080))) (.node 28101387600 (.node 27702314640 (.leaf 27666500400) (.leaf 27935107200)) (.node 28245497280 (.leaf 28167899760) (.leaf 28297228960))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 26627887440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 25237452240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 29254265040 (.node 28966045680 (.node 28533716640 (.leaf 28517088600) (.leaf 28705113360)) (.node 29150801680 (.leaf 29099070000) (.leaf 29176667520))) (.node 29448258840 (.node 29331862560 (.leaf 29313955440) (.leaf 29398374720)) (.node 29564655120 (.leaf 29537267760) (.leaf 29736186480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30352568400 (.node 30112402320 (.node 30030240240 (.leaf 29830703760) (.leaf 30107837760)) (.node 30263032800 (.leaf 30159569440) (.leaf 30340630320))) (.node 30695361840 (.node 30396057120 (.leaf 30379429080) (.leaf 30687536880)) (.node 31064873840 (.leaf 30961410480) (.leaf 31168337200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29797447680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31892580720 (.node 31391181360 (.node 31262671440 (.leaf 31260715200) (.leaf 31271800560)) (.node 31659788160 (.leaf 31426995600) (.leaf 31826068560))) (.node 32125373280 (.node 32015103120 (.leaf 31970178240) (.leaf 32073641600)) (.node 32429794320 (.leaf 32358165840) (.leaf 32690726640))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33522128640 (.node 33123055680 (.node 33056543520 (.leaf 32978946000) (.leaf 33082409360)) (.node 33444531120 (.leaf 33289336080) (.leaf 33468407280))) (.node 34507020240 (.node 33987713760 (.leaf 33555384720) (.leaf 34420042800)) (.node 34893018160 (.leaf 34530896400) (.leaf 34918884000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32823750960 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31194203040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 28400692320 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 21701439760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36082846800 (.node 35545633200 (.node 35151676560 (.leaf 35127172080) (.leaf 35284700880)) (.node 35617261680 (.leaf 35562486960) (.leaf 35850054240))) (.node 36584246160 (.node 36315639360 (.leaf 36137621520) (.leaf 36548431920)) (.node 36712756080 (.leaf 36703626960) (.leaf 36714712320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37712394720 (.node 37193088240 (.node 36910553680 (.leaf 36807090320) (.leaf 37169212080)) (.node 37287890640 (.leaf 37280065680) (.leaf 37406088720))) (.node 38177979840 (.node 37867589760 (.leaf 37764126400) (.leaf 38144723760)) (.node 38410772400 (.leaf 38231701200) (.leaf 38577052800))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36781224480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39458338920 (.node 39009381840 (.node 38721162480 (.leaf 38643564960) (.leaf 38876357520)) (.node 39341942640 (.leaf 39270314160) (.leaf 39441710880))) (.node 39807527760 (.node 39678198560 (.leaf 39574735200) (.leaf 39729930240)) (.node 40040320320 (.leaf 39874039920) (.leaf 40273112880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 40738698000 (.node 40518157680 (.node 40439393280 (.leaf 40389509160) (.leaf 40505905440)) (.node 40635234640 (.leaf 40531771280) (.leaf 40661100480))) (.node 41347540080 (.node 41304051360 (.leaf 41204283120) (.leaf 41320679400)) (.node 41437075680 (.leaf 41359478160) (.leaf 41540539040))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40308927120 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38617699120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 42368245920 (.node 41902660800 (.node 41669868240 (.leaf 41592270720) (.leaf 41869404720)) (.node 42162840720 (.leaf 42135453360) (.leaf 42251849640))) (.node 42549306800 (.node 42445843440 (.leaf 42386153040) (.leaf 42523440960)) (.node 42734062800 (.leaf 42601038480) (.leaf 42737975280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 43454611200 (.node 43183019880 (.node 43066623600 (.leaf 42911428560) (.leaf 43166391840)) (.node 43313109840 (.leaf 43299416160) (.leaf 43424766000))) (.node 43997793840 (.node 43598720880 (.leaf 43532208720) (.leaf 43765001280)) (.node 44230586400 (.leaf 44031049920) (.leaf 44359915600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 42797074320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 45368683360 (.node 45072221040 (.node 44928964080 (.leaf 44463378960) (.leaf 45028732320)) (.node 45316951680 (.leaf 45161756640) (.leaf 45328037040))) (.node 45860134320 (.node 45472146720 (.leaf 45394549200) (.leaf 45549744240)) (.node 45909143280 (.leaf 45893390400) (.leaf 46092926880))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 46758048480 (.node 46377451120 (.node 46248121920 (.leaf 46170524400) (.leaf 46273987760)) (.node 46558512000 (.leaf 46458743760) (.leaf 46636109520))) (.node 47179292160 (.node 47101694640 (.leaf 46791304560) (.leaf 47149446960)) (.node 47323401840 (.leaf 47231023840) (.leaf 47334487200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 46110834000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 44385781440 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 41587706160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 48620388960 (.node 48188059920 (.node 47755730880 (.leaf 47722474800) (.leaf 47955267360)) (.node 48291523280 (.leaf 48265657440) (.leaf 48420852480))) (.node 49052718000 (.node 48763194480 (.leaf 48653645040) (.leaf 49041632640)) (.node 49196827680 (.leaf 49145096000) (.leaf 49226672880))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 50205595440 (.node 49917376080 (.node 49740010320 (.leaf 49584815280) (.leaf 49817607840)) (.node 50102132080 (.leaf 49998668720) (.leaf 50127997920))) (.node 50515985520 (.node 50283192960 (.leaf 50265285840) (.leaf 50482729440)) (.node 50826375600 (.leaf 50748778080) (.leaf 50981570640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 49338329040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 52145533440 (.node 51447155760 (.node 51303898800 (.leaf 51300128880) (.leaf 51347387520)) (.node 51990338400 (.leaf 51912740880) (.leaf 52016204240))) (.node 52378326000 (.node 52342511760 (.leaf 52261929720) (.leaf 52345069920)) (.node 52777398960 (.leaf 52611118560) (.leaf 52843911120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 53638144560 (.node 53209728000 (.node 53076703680 (.leaf 52951353840) (.leaf 53193099960)) (.node 53464691280 (.leaf 53309496240) (.leaf 53579045520))) (.node 53852678880 (.node 53775081360 (.leaf 53642057040) (.leaf 53826813040)) (.node 53989966800 (.leaf 53930276400) (.leaf 54007873920))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 52921508640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 51059168160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 54788413680 (.node 54473459040 (.node 54213279120 (.leaf 54124270200) (.leaf 54240666480)) (.node 54706251600 (.leaf 54506715120) (.leaf 54783849120))) (.node 55028579760 (.node 54939044160 (.leaf 54835580800) (.leaf 55016641680)) (.node 55072068480 (.leaf 55055440440) (.leaf 55363548240))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 56067192720 (.node 55844348560 (.node 55715019360 (.leaf 55637421840) (.leaf 55740885200)) (.node 55936726560 (.leaf 55870214400) (.leaf 55986610680))) (.node 56568592080 (.node 56335799520 (.leaf 56103006960) (.leaf 56502079920)) (.node 56691114480 (.leaf 56646189600) (.leaf 56749652960))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 55404629280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 57799067040 (.node 57499762320 (.node 57105805680 (.leaf 57034177200) (.leaf 57366738000)) (.node 57732554880 (.leaf 57654957360) (.leaf 57758420720))) (.node 58231396080 (.node 58144418640 (.leaf 57965347440) (.leaf 58198140000)) (.node 58611993440 (.leaf 58508530080) (.leaf 58663725120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 59672492880 (.node 59569029520 (.node 59183031600 (.leaf 59096054160) (.leaf 59206907760)) (.node 59661407520 (.leaf 59594895360) (.leaf 59663363760))) (.node 60221644560 (.node 59960712240 (.leaf 59827687920) (.leaf 60060480480)) (.node 60293273040 (.leaf 60238498320) (.leaf 60526065600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 58970031120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 56801384640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 54074386080 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 47612925360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34996481520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 44 53 23279256000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (44 * maximumGapScale : ℕ) 21
      (53 * (maximumGapScale / 10) : ℕ) 60526065600 =
      [0, 0, 3491888400, 3491888400, 4655851200, 12105213120, 12105213120, 14665931280, 14665931280, 29564655120, 29564655120, 34453298880, 34453298880, 57732554880, 57732554880, 72631278720, 72631278720, 94746571920, 94746571920, 98471252880, 98471252880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 44 53 60526065600 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 44 53 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 44 53 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 44 53 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 44 53 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 44 53 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 44 53 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 44 53 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 44 53 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 44 53 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 44 53 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 44 53 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 44 53 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 44 53 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 44 53 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 44 53 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 44 53 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 44 53 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 44 53 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 44 53 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 44 53 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 44 53 20 phases = true := by
  decide +kernel

theorem exactSample_44_53 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 44 53 (by decide) 23279256000 60526065600 phases ?_ phasesBound witnessGap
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
