import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 665121600 (.node 164324160 (.node 77597520 (.leaf 0) .empty) (.leaf 436486050)) (.node 931170240 (.leaf 761866560) (.leaf 973496160))) (.node 1551950400 (.node 1500218720 (.leaf 1448487040) (.leaf 1513151640)) (.node 2061876960 (.leaf 1696060080) (.leaf 2153331180))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3458632320 (.node 2896974080 (.node 2793510720 (.node 2726998560 (.leaf 2523961440) .empty) (.leaf 2871108240)) (.node 2957834880 (.leaf 2948705760) (.leaf 3229996770))) (.node 3724680960 (.node 3491888400 (.leaf 3478194720) (.leaf 3555377280)) (.node 4241997760 (.leaf 3767006880) (.leaf 4293729440))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2327925600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5664618960 (.node 5317472160 (.node 4946841900 (.node 4489570800 (.leaf 4345461120) .empty) (.leaf 5121436320)) (.node 5520509280 (.leaf 5431826400) (.leaf 5587021440))) (.node 6252143040 (.node 5742216480 (.leaf 5690484800) (.leaf 6023507490)) (.node 6285399120 (.leaf 6271705440) (.leaf 6348888000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7914947040 (.node 7100173080 (.node 6917264640 (.leaf 6560517600) (.leaf 7087240160)) (.node 7283081520 (.leaf 7138971840) (.leaf 7740352620))) (.node 8458129680 (.node 8314020000 (.leaf 8225337120) (.leaf 8380532160)) (.node 8535727200 (.leaf 8483995520) (.leaf 8846117280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6518191680 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4306662360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9932482560 (.node 9354028320 (.node 9142398720 (.node 9078909840 (.leaf 9065216160) .empty) (.leaf 9311702400)) (.node 9880750880 (.leaf 9710775360) (.leaf 9893683800))) (.node 11018847840 (.node 10487917440 (.leaf 10076592240) (.leaf 10708457760)) (.node 11174042880 (.leaf 11107530720) (.leaf 11251640400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12105213120 (.node 11858726880 (.node 11639628000 (.leaf 11329237920) (.leaf 11839164480)) (.node 11935909440 (.leaf 11872420560) (.leaf 12047014980))) (.node 12674261600 (.node 12379086720 (.leaf 12147539040) (.leaf 12504286080)) (.node 12725993280 (.leaf 12687194520) (.leaf 12870102960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11303372080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14433138720 (.node 13967553600 (.node 13812358560 (.node 13763860110 (.leaf 13501968480) .empty) (.leaf 13901041440)) (.node 14096882800 (.leaf 14045151120) (.leaf 14122748640))) (.node 14840525700 (.node 14665931280 (.leaf 14517790560) (.leaf 14729420160)) (.node 15172597440 (.leaf 14898723840) (.leaf 15297796800))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16838661840 (.node 16557370830 (.node 15519504000 (.leaf 15480705240) (.leaf 16295479200)) (.node 16694552160 (.leaf 16605869280) (.leaf 16761064320))) (.node 17311301280 (.node 16916259360 (.leaf 16890393520) (.leaf 17226649440)) (.node 17522930880 (.leaf 17459442000) (.leaf 17634036420))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15467772320 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13281428160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9045653760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18756429120 (.node 18274215960 (.node 18091307520 (.node 17966108160 (.leaf 17725490640) .empty) (.leaf 18261283040)) (.node 18451873440 (.leaf 18313014720) (.leaf 18623404800))) (.node 19709770080 (.node 19399380000 (.leaf 19350881550) (.leaf 19488062880)) (.node 20104812000 (.leaf 20020160160) (.leaf 20252952720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21245384160 (.node 20884818240 (.node 20519001360 (.node 20485745280 (.leaf 20427547140) .empty) (.leaf 20759618880)) (.node 21067726680 (.leaf 21054793760) (.leaf 21106525440))) (.node 22144392270 (.node 21416915520 (.leaf 21279978720) (.leaf 21549939840)) (.node 22503280800 (.leaf 22281573600) (.leaf 22580878320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20316441600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23900036160 (.node 23279256000 (.node 23109952320 (.node 23046463440 (.leaf 22898322720) .empty) (.leaf 23221057860)) (.node 23678328960 (.leaf 23312512080) (.leaf 23861237400))) (.node 24210426240 (.node 23951767840 (.leaf 23938834920) (.leaf 24073489440)) (.node 24937902990 (.leaf 24343450560) (.leaf 25025200200))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26072766720 (.node 25691833440 (.node 25374389040 (.leaf 25296791520) (.leaf 25607181600)) (.node 25903463040 (.leaf 25839974160) (.leaf 26014568580))) (.node 26693546880 (.node 26415829440 (.leaf 26106022800) (.leaf 26654748120)) (.node 26745278560 (.leaf 26732345640) (.leaf 26867000160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25075084320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22813670880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28533716640 (.node 28167899760 (.node 28090302240 (.node 27868595040 (.leaf 27136961280) .empty) (.leaf 28116168080)) (.node 28400692320 (.leaf 28273714560) (.leaf 28485344160))) (.node 28899533520 (.node 28808079300 (.leaf 28633484880) (.leaf 28866277440)) (.node 29448258840 (.leaf 29209340160) (.leaf 29487057600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30909678800 (.node 29930472000 (.node 29660510880 (.leaf 29538789280) (.leaf 29797447680)) (.node 30662105760 (.leaf 30180870720) (.leaf 30883812960))) (.node 31278854880 (.node 31067225280 (.leaf 30961410480) (.leaf 31194203040)) (.node 31426995600 (.leaf 31327227360) (.leaf 31601590020))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29525856360 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32723982720 (.node 32319367080 (.node 32241769560 (.node 32125373280 (.leaf 31693044240) .empty) (.leaf 32280568320)) (.node 32590958400 (.leaf 32332300000) (.leaf 32678255610))) (.node 33703189520 (.node 33455616480 (.leaf 32974381440) (.leaf 33677323680)) (.node 33860736000 (.leaf 33754921200) (.leaf 33987713760))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 35112877800 (.node 34453298880 (.node 34379785440 (.leaf 34120738080) (.leaf 34395100740)) (.node 34918884000 (.leaf 34486554960) (.leaf 35074079040))) (.node 35517493440 (.node 35384469120 (.leaf 35125810720) (.leaf 35471766330)) (.node 35767892160 (.leaf 35694859200) (.leaf 36470834400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 34072365600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31659788160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27003936960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17692234560 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 37712394720 (.node 36914248800 (.node 36781224480 (.node 36654246720 (.leaf 36548431920) .empty) (.leaf 36865876320)) (.node 37188611460 (.leaf 37173296160) (.leaf 37246809600))) (.node 38177979840 (.node 37906388520 (.leaf 37867589760) (.leaf 37919321440)) (.node 38311004160 (.leaf 38265277050) (.leaf 38488369920))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 39982122180 (.node 39447757440 (.node 39316076800 (.node 39264345120 (.leaf 39081762720) .empty) (.leaf 39341942640)) (.node 39659387040 (.leaf 39574735200) (.leaf 39707759520))) (.node 40505905440 (.node 40156716600 (.leaf 40040320320) (.leaf 40372881120)) (.node 40699899240 (.leaf 40661100480) (.leaf 40712832160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 38561402880 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 42109587520 (.node 41875273440 (.node 41104514880 (.node 41058787770 (.leaf 40971490560) .empty) (.leaf 41281880640)) (.node 42029638560 (.leaf 41902660800) (.leaf 42057855840))) (.node 42368245920 (.node 42241268160 (.leaf 42135453360) (.leaf 42343741440)) (.node 42775632900 (.leaf 42501270240) (.leaf 43166391840))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 44075391360 (.node 43558074560 (.node 43493409960 (.leaf 43454611200) (.leaf 43506342880)) (.node 43852298490 (.leaf 43765001280) (.leaf 43898025600))) (.node 44928964080 (.node 44696171520 (.leaf 44668784160) (.leaf 44823149280)) (.node 45137252160 (.leaf 45034778880) (.leaf 45161756640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 43299416160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 40764563840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46558512000 (.node 46248121920 (.node 45959902560 (.node 45782536800 (.leaf 45569143620) .empty) (.leaf 46092926880)) (.node 46299853600 (.leaf 46286920680) (.leaf 46351585280))) (.node 47489682240 (.node 46868902080 (.leaf 46691536320) (.leaf 47462294880)) (.node 47722474800 (.leaf 47616660000) (.leaf 95511461760))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 96789973280 (.node 96542400240 (.node 96176583360 (.leaf 96085129140) (.leaf 96220924800)) (.node 96725308680 (.leaf 96686509920) (.leaf 96738241600))) (.node 97264964160 (.node 97053334560 (.leaf 96841704960) (.leaf 97074497520)) (.node 97573338720 (.leaf 97307290080) (.leaf 97801974270))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 95910534720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 99335910960 (.node 98704045440 (.node 98238460320 (.node 98160862800 (.leaf 98091433440) .empty) (.leaf 98304972480)) (.node 98970094080 (.leaf 98878639860) (.leaf 99014435520))) (.node 99596416920 (.node 99531752320 (.leaf 99518819400) (.leaf 99583484000)) (.node 99846845280 (.leaf 99635215680) (.leaf 99868008240))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 101031971040 (.node 100682782200 (.node 100366849440 (.leaf 100100800800) (.leaf 100595484990)) (.node 100884944160 (.leaf 100867646880) (.leaf 100954373520))) (.node 101763604800 (.node 101497556160 (.leaf 101388006720) (.leaf 101672150580)) (.node 101963141280 (.leaf 101807946240) (.leaf 102312330120))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 100058474880 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 98074136160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 45294780960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 103747884240 (.node 102661518960 (.node 102428726400 (.node 102389927640 (.leaf 102376994720) .empty) (.leaf 102640356000)) (.node 102894311520 (.leaf 102851985600) (.leaf 103160360160))) (.node 104191298640 (.node 103825481760 (.leaf 103773750080) (.leaf 104181517440)) (.node 104465661300 (.leaf 104291066880) (.leaf 104557115520))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 105455029680 (.node 105170505440 (.node 105105840840 (.leaf 104756652000) (.leaf 105118773760)) (.node 105222237120 (.leaf 105183438360) (.leaf 105433866720))) (.node 106055389440 (.node 105687822240 (.leaf 105645496320) (.leaf 105953870880)) (.node 106541394960 (.leaf 106308602400) (.leaf 106567260800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 104601456960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 107964016160 (.node 107350626240 (.node 107084577600 (.node 106984809360 (.leaf 106975028160) .empty) (.leaf 107259172020)) (.node 107550162720 (.leaf 107394967680) (.leaf 107899351560))) (.node 108248540400 (.node 108015747840 (.leaf 107976949080) (.leaf 108227377440)) (.node 108439007040 (.leaf 108335837610) (.leaf 108481332960))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 109878088320 (.node 109360771520 (.node 109102113120 (.leaf 108848900160) (.leaf 109334905680)) (.node 109768538880 (.leaf 109412503200) (.leaf 109778320080))) (.node 110288898720 (.node 110144136960 (.leaf 110052682740) (.leaf 110188478400)) (.node 110757526880 (.leaf 110343673440) (.leaf 110770459800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 108747381600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 106618992480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 112206013920 (.node 111540892320 (.node 111129348330 (.node 111042051120 (.leaf 111020888160) .empty) (.leaf 111274843680)) (.node 112128416400 (.leaf 111895623840) (.leaf 112180148080))) (.node 113137184160 (.node 112846193460 (.leaf 112571830800) (.leaf 113082409440)) (.node 113563970520 (.leaf 113551037600) (.leaf 113602769280))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 114973658800 (.node 114068354400 (.node 113922859050 (.leaf 113835561840) (.leaf 114019345440)) (.node 114689134560 (.leaf 114334403040) (.leaf 114921927120))) (.node 115814298600 (.node 115365341520 (.leaf 114999524640) (.leaf 115639704180)) (.node 115930694880 (.leaf 115875920160) (.leaf 116344548320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 113814398880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 117767169520 (.node 116812856160 (.node 116629072560 (.node 116607909600 (.leaf 116396280000) .empty) (.leaf 116716369770)) (.node 117482645280 (.leaf 117127913760) (.leaf 117715437840))) (.node 118669430880 (.node 118158852240 (.leaf 117793035360) (.leaf 118433214900)) (.node 119138059040 (.leaf 118724205600) (.leaf 119150991960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 121226725620 (.node 119921424480 (.node 119422583280 (.leaf 119401420320) (.leaf 119509880490)) (.node 120586546080 (.leaf 120276156000) (.leaf 120952362960))) (.node 121983301440 (.node 121931569760 (.leaf 121517716320) (.leaf 121944502680)) (.node 122216094000 (.leaf 122194931040) (.leaf 123380056800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 119189790720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 116357481240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 110809258560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 102325263040 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 36522566080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 6 30429313200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 20519001360 =
      [0, 4090497840, 4822131600, 6584703840, 13801273200, 13801273200, 44230586400, 46891072800, 49085974080, 59229078480, 70702426080, 77187361680, 86000222880, 90123976800, 90556305840, 102461982480, 104690139840, 109079942400, 129233126880, 129399407280, 134520843600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 6 20519001360 = 30429313200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 6 20 phases = true := by
  decide +kernel

theorem exactSample_65_6 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((30429313200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 6 (by decide) 30429313200 20519001360 phases ?_ phasesBound witnessGap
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
