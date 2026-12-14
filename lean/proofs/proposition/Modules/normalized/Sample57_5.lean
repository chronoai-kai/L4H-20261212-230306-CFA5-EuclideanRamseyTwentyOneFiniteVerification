import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 387987600 (.node 290990700 (.leaf 232792560) (.leaf 332560800)) (.node 581981400 (.leaf 498841200) (.leaf 626749200))) (.node 1522105200 (.node 1300899600 (.leaf 1163962800) (.leaf 1496523600)) (.node 1629547920 (.leaf 1600448850) (.leaf 1829084400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2909907000 (.node 2618916300 (.node 2095133040 (.leaf 2010481200) (.leaf 2433740400)) (.node 2715913200 (.leaf 2660486400) (.leaf 2826766800))) (.node 3628825200 (.node 3259095840 (.leaf 2954674800) (.leaf 3491888400)) (.node 3850030800 (.leaf 3824449200) (.leaf 3879876000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1939938000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4888643760 (.node 4423058640 (.node 4267863600 (.leaf 4157010000) (.leaf 4338406800)) (.node 4655851200 (.leaf 4450446000) (.leaf 4761666000))) (.node 5237832600 (.node 5043838800 (.leaf 4946841900) (.leaf 5154692400)) (.node 5587021440 (.leaf 5282600400) (.leaf 5819814000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6778371600 (.node 6285399120 (.node 6207801600 (.leaf 6177956400) (.leaf 6256300050)) (.node 6666332400 (.leaf 6484935600) (.leaf 6750984240))) (.node 7274767500 (.node 7089591600 (.leaf 6983776800) (.leaf 7216569360)) (.node 7482618000 (.leaf 7371764400) (.leaf 7565758200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6152374800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3928374450 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8994258000 (.node 8505882000 (.node 8147739600 (.leaf 7914947040) (.leaf 8480300400)) (.node 8613324720 (.leaf 8535727200) (.leaf 8812861200))) (.node 9401238000 (.node 9106297200 (.leaf 9078909840) (.leaf 9311702400)) (.node 9544494960 (.leaf 9417517200) (.leaf 9699690000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11140786800 (.node 10475665200 (.node 9976824000 (.leaf 9893683800) (.leaf 10242872640)) (.node 10833807600 (.leaf 10808226000) (.leaf 10941250320))) (.node 11434222800 (.node 11322183600 (.leaf 11251640400) (.leaf 11406835440)) (.node 11729163600 (.leaf 11639628000) (.leaf 11745442800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9810543600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12570798240 (.node 12255843600 (.node 12138469200 (.leaf 12027615600) (.leaf 12221609400)) (.node 12338005680 (.leaf 12304749600) (.leaf 12512600100))) (.node 13468712400 (.node 13161733200 (.leaf 12803590800) (.leaf 13269175920)) (.node 13579566000 (.leaf 13531067550) (.leaf 13734761040))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14632675200 (.node 14355541200 (.node 14073368400 (.leaf 14057089200) (.leaf 14200346160)) (.node 14549535000 (.leaf 14496627600) (.leaf 14583769200))) (.node 15131516400 (.node 14840525700 (.leaf 14665931280) (.leaf 14898723840)) (.node 15597101520 (.leaf 15489658800) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13967553600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11872420560 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7648898400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16683466800 (.node 16295479200 (.node 15907491600 (.leaf 15858993150) (.leaf 16062686640)) (.node 16401294000 (.leaf 16385014800) (.leaf 16528271760))) (.node 16960600800 (.node 16877460600 (.leaf 16824553200) (.leaf 16911694800)) (.node 17126881200 (.leaf 16993856880) (.leaf 17168451300))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18712940400 (.node 18186918750 (.node 18124563600 (.leaf 17925027120) (.leaf 18157819680)) (.node 18457124400 (.leaf 18390612240) (.leaf 18623404800))) (.node 19152478800 (.node 18856197360 (.leaf 18729219600) (.leaf 19011392400)) (.node 19239620400 (.leaf 19205386200) (.leaf 19288526400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17459442000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20514844350 (.node 19787367600 (.node 19496376900 (.leaf 19454806800) (.leaf 19608296400)) (.node 20452489200 (.leaf 20061241200) (.leaf 20485745280))) (.node 21040866000 (.node 20785050000 (.leaf 20718537840) (.leaf 20951330400)) (.node 21184122960 (.leaf 21057145200) (.leaf 21480404400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22697274600 (.node 21824302500 (.node 21649708080 (.leaf 21616452000) (.leaf 21782732400)) (.node 22115293200 (.leaf 21936222000) (.leaf 22389166800))) (.node 22891268400 (.node 22813670880 (.leaf 22780414800) (.leaf 22842769950)) (.node 23162859720 (.leaf 23112975600) (.leaf 23279256000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21533311800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19321782480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24264147600 (.node 23861237400 (.node 23512048560 (.leaf 23385070800) (.leaf 23808330000)) (.node 24110658000 (.leaf 23977633680) (.leaf 24152228100))) (.node 25108340400 (.node 24717092400 (.leaf 24443218800) (.leaf 25025200200)) (.node 25219194000 (.leaf 25141596480) (.leaf 25440901200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26480153700 (.node 26136255600 (.node 25839974160 (.leaf 25696717200) (.leaf 25995169200)) (.node 26305559280 (.leaf 26189163000) (.leaf 26438583600))) (.node 26771144400 (.node 26592073200 (.leaf 26559514800) (.leaf 26604864000)) (.node 27353125800 (.leaf 27045018000) (.leaf 27436266000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25607181600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 28517088600 (.node 27935107200 (.node 27768826800 (.leaf 27547119600) (.leaf 27866638800)) (.node 28323094800 (.leaf 28167899760) (.leaf 28464181200))) (.node 28887440400 (.node 28766509200 (.leaf 28633484880) (.leaf 28808079300)) (.node 28932789600 (.leaf 28919998800) (.leaf 29099070000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30263032800 (.node 29875045200 (.node 29797447680 (.leaf 29764191600) (.leaf 29815354800)) (.node 30117537450 (.leaf 30096752400) (.leaf 30194564400))) (.node 31094434800 (.node 30792106800 (.leaf 30651020400) (.leaf 30961410480)) (.node 31215366000 (.leaf 31136004900) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29681051400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27469522080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23368791600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15796638000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 32445463050 (.node 32125373280 (.node 31426995600 (.leaf 31260715200) (.leaf 32008977000)) (.node 32202970800 (.leaf 32143280400) (.leaf 32424678000))) (.node 33120032400 (.node 32590958400 (.leaf 32522490000) (.leaf 32823750960)) (.node 33366933600 (.leaf 33289336080) (.leaf 33463930500))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 34752603600 (.node 34336902600 (.node 33588640800 (.leaf 33575850000) (.leaf 33754921200)) (.node 34471206000 (.leaf 34453298880) (.leaf 34530896400))) (.node 35151676560 (.node 34850415600 (.leaf 34773388650) (.leaf 34918884000)) (.node 35617261680 (.leaf 35447958000) (.leaf 35672036400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 33543291600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 36781224480 (.node 35916566400 (.node 35871217200 (.leaf 35791856100) (.leaf 35903775600)) (.node 36432035640 (.leaf 36082846800) (.leaf 36664828200))) (.node 37101314250 (.node 36858822000 (.leaf 36799131600) (.leaf 37080529200)) (.node 37413090000 (.leaf 37246809600) (.leaf 37479602160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 38622402000 (.node 38119781700 (.node 37999962000 (.leaf 37945187280) (.leaf 38022784800)) (.node 38244492000 (.leaf 38199142800) (.leaf 38410772400))) (.node 39127057200 (.node 38992753800 (.leaf 38876357520) (.leaf 39109150080)) (.node 39408454800 (.leaf 39186747600) (.leaf 39429239850))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 37634797200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 35694859200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 40572417600 (.node 40273112880 (.node 39962722800 (.leaf 39807527760) (.leaf 40022413200)) (.node 40447707300 (.leaf 40327887600) (.leaf 40527068400))) (.node 41320679400 (.node 40950327600 (.leaf 40738698000) (.leaf 41204283120)) (.node 41454982800 (.leaf 41437075680) (.leaf 41514673200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 42854994000 (.node 42290648400 (.node 42068941200 (.leaf 41736380400) (.leaf 42135453360)) (.node 42601038480 (.leaf 42350338800) (.leaf 42655813200))) (.node 86521234800 (.node 86366039760 (.leaf 43066623600) (.leaf 86450691600)) (.node 86831624880 (.leaf 86632088400) (.leaf 86860723950))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 41669868240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 87962331600 (.node 87297210000 (.node 86964649200 (.leaf 86939067600) (.leaf 87160273200)) (.node 87834423600 (.leaf 87530002560) (.leaf 87879191400))) (.node 88228380240 (.node 88128612000 (.leaf 88073185200) (.leaf 88170182100)) (.node 88693965360 (.leaf 88461172800) (.leaf 88778617200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 89625135600 (.node 89201876400 (.node 89159550480 (.leaf 89043154200) (.leaf 89188649550)) (.node 89488198800 (.leaf 89292574800) (.leaf 89508739320))) (.node 90309819600 (.node 90162349200 (.leaf 89857928160) (.leaf 90207117000)) (.node 90456537600 (.leaf 90401110800) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 88849160400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 86873950800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 39741015600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 91487476080 (.node 91057705200 (.node 90789098400 (.leaf 90556305840) (.leaf 91021890960)) (.node 91177086000 (.leaf 91106542800) (.leaf 91371079800))) (.node 92185853760 (.node 91620500400 (.leaf 91529802000) (.leaf 91953061200)) (.node 92490274800 (.leaf 92341048800) (.leaf 92535042600))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 93385630800 (.node 92884231440 (.node 92784463200 (.leaf 92729036400) (.leaf 92826033300)) (.node 93117024000 (.leaf 92950743600) (.leaf 93349816560))) (.node 93815401680 (.node 93505011600 (.leaf 93434468400) (.leaf 93699005400)) (.node 93948426000 (.leaf 93857727600) (.leaf 94280986800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 92637745200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 95212157040 (.node 94862968200 (.node 94746571920 (.leaf 94668974400) (.leaf 94818200400)) (.node 95112388800 (.leaf 94965670800) (.leaf 95153958900))) (.node 95713556400 (.node 95444949600 (.leaf 95278669200) (.leaf 95677742160)) (.node 95832937200 (.leaf 95762394000) (.leaf 96026931000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 97293596400 (.node 96608912400 (.node 96276351600 (.leaf 96185653200) (.leaf 96463417050)) (.node 97074497520 (.leaf 96996900000) (.leaf 97146126000))) (.node 97606594800 (.node 97481884500 (.leaf 97440314400) (.leaf 97540082640)) (.node 98005667760 (.leaf 97772875200) (.leaf 98041482000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 96143327280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 94513779360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 99402423120 (.node 98513578800 (.node 98354856600 (.leaf 98160862800) (.leaf 98471252880)) (.node 98791342650 (.leaf 98604277200) (.leaf 98936838000))) (.node 100100800800 (.node 99809810100 (.leaf 99712813200) (.leaf 99934520400)) (.node 100369407600 (.leaf 100333593360) (.leaf 100443142800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 102040738800 (.node 100932202800 (.node 100799178480 (.leaf 100682782200) (.leaf 100841504400)) (.node 101264763600 (.leaf 101119268250) (.leaf 101730348720))) (.node 102697333200 (.node 102262446000 (.leaf 102137735700) (.leaf 102428726400)) (.node 102777915240 (.leaf 102771068400) (.leaf 102816714000))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 100488788400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 104465661300 (.node 103447193850 (.node 103169430000 (.leaf 103127104080) (.leaf 103260128400)) (.node 104058274320 (.leaf 103592689200) (.leaf 104368664400))) (.node 105098994000 (.node 104756652000 (.leaf 104590371600) (.leaf 105025258800)) (.node 105338633400 (.leaf 105144639600) (.leaf 105455029680))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 107353184400 (.node 106386199920 (.node 105775119450 (.leaf 105588054000) (.leaf 105920614800)) (.node 106918297200 (.leaf 106793586900) (.leaf 107084577600))) (.node 107825281200 (.node 107666559000 (.leaf 107472565200) (.leaf 107782955280)) (.node 109412503200 (.leaf 108248540400) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 105497355600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 103010707800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 98115217200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 90498107700 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31247924400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 5 25607181600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 33754921200 =
      [0, 0, 0, 18623404800, 18623404800, 20951330400, 20951330400, 27935107200, 27935107200, 53542288800, 53542288800, 60526065600, 67509842400, 76821544800, 76821544800, 90789098400, 90789098400, 95444949600, 97772875200, 104756652000, 111740428800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 5 33754921200 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 5 20 phases = true := by
  decide +kernel

theorem exactSample_57_5 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 5 (by decide) 25607181600 33754921200 phases ?_ phasesBound witnessGap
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
