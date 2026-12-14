import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1034633600 (.node 698377680 (.node 543182640 (.node 399072960 (.leaf 349188840) .empty) (.leaf 598609440)) (.node 931170240 (.leaf 783029520) (.leaf 967926960))) (.node 1798851600 (.node 1460244240 (.node 1430011440 (.leaf 1121636880) .empty) (.leaf 1551950400)) (.node 1829084400 (.leaf 1804142340) (.leaf 1939938000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3336693360 (.node 2909907000 (.node 2560718160 (.node 2327925600 (.leaf 2146864720) .empty) (.leaf 2860022880)) (.node 3259095840 (.leaf 3059559360) (.leaf 3312817200))) (.node 3724680960 (.node 3384445680 (.leaf 3348631440) (.leaf 3414290880)) (.node 3931607680 (.leaf 3890961360) (.leaf 3957473520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2137458960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5638753120 (.node 5320972800 (.node 4733448720 (.node 4526522000 (.leaf 4290034320) .empty) (.leaf 5121436320)) (.node 5470625160 (.leaf 5354228880) (.leaf 5600715120))) (.node 5984138160 (.node 5792426640 (.leaf 5716350640) (.leaf 5975009040)) (.node 6130204080 (.leaf 6052606560) (.leaf 6175849680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6906179280 (.node 6750984240 (.node 6576389820 (.node 6518191680 (.leaf 6351911280) .empty) (.leaf 6628461840)) (.node 6822612720 (.leaf 6786798480) (.leaf 6828581760))) (.node 7526959440 (.node 7428198960 (.leaf 7089591600) (.leaf 7449361920)) (.node 7682154480 (.leaf 7582386240) (.leaf 7766806320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6285399120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4015671660 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9130641520 (.node 8147739600 (.node 8074226160 (.node 8031343320 (.leaf 7940812880) .empty) (.leaf 8105413680)) (.node 8812861200 (.leaf 8535727200) (.leaf 8846117280))) (.node 9893683800 (.node 9389299920 (.leaf 9211934160) (.leaf 9544494960)) (.node 10165275120 (.leaf 10043336160) (.leaf 10224965520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11432701280 (.node 11096445360 (.node 10320470160 (.node 10296594000 (.leaf 10260779760) .empty) (.leaf 10941250320)) (.node 11348637300 (.leaf 11273811120) (.leaf 11355103760))) (.node 12105213120 (.node 11672884080 (.leaf 11639628000) (.leaf 11950018080)) (.node 12454401960 (.leaf 12338005680) (.leaf 12504286080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10242872640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13698946800 (.node 13139846720 (.node 13036383360 (.node 12803590800 (.leaf 12703822560) .empty) (.leaf 13057546320)) (.node 13543049520 (.leaf 13396153680) (.leaf 13657163520))) (.node 13926472560 (.node 13770575280 (.leaf 13734761040) (.leaf 13812358560)) (.node 14118184080 (.leaf 14073368400) (.leaf 14411975760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15829894080 (.node 15131516400 (.node 14965236000 (.node 14924589680 (.leaf 14665931280) .empty) (.leaf 15015120120)) (.node 15364308960 (.leaf 15180525360) (.leaf 15519504000))) (.node 16373076720 (.node 16120884780 (.leaf 16036820800) (.leaf 16195710960)) (.node 17149051920 (.leaf 16528271760) (.leaf 17172928080))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14433138720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12544932400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7781922720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18623404800 (.node 18080222160 (.node 17575838280 (.node 17426185920 (.leaf 17226649440) .empty) (.leaf 17925027120)) (.node 18338880560 (.leaf 18257587920) (.leaf 18545807280))) (.node 19321782480 (.node 18933794880 (.node 18681602940 (.leaf 18656660880) .empty) (.leaf 19025501040)) (.node 19528709200 (.leaf 19364108400) (.leaf 19554575040))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20611095120 (.node 20020160160 (.node 19887135840 (.node 19787367600 (.leaf 19702715760) .empty) (.leaf 19942562640)) (.node 20379930480 (.leaf 20041323120) (.leaf 20563342800))) (.node 20718537840 (.node 20646909360 (.leaf 20640940320) (.leaf 20682723600)) (.node 20893132260 (.leaf 20841060240) (.leaf 20951330400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19687599360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22115293200 (.node 21753171440 (.node 21494513040 (.node 21485383920 (.leaf 21339318000) .empty) (.leaf 21677095440)) (.node 21998896920 (.leaf 21868806960) (.leaf 22060518480))) (.node 22736073360 (.node 22286824560 (.leaf 22148549280) (.leaf 22348085760)) (.node 23179487760 (.leaf 22943000080) (.leaf 23201658480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24156704880 (.node 24055231200 (.node 23578560720 (.node 23537914400 (.leaf 23512048560) .empty) (.leaf 23744841120)) (.node 24120890640 (.leaf 24085076400) (.leaf 24132828720))) (.node 24908803920 (.node 24559615080 (.leaf 24210426240) (.leaf 24609499200)) (.node 25322657360 (.leaf 25141596480) (.leaf 25332063120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23453850420 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21117610800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26434888480 (.node 26009277840 (.node 25762376640 (.node 25670670480 (.leaf 25640437680) .empty) (.leaf 25917571680)) (.node 26347885200 (.leaf 26039510640) (.leaf 26357290960))) (.node 26870912640 (.node 26686492560 (.leaf 26538351840) (.leaf 26771144400)) (.node 27120333240 (.leaf 27070449120) (.leaf 27469522080))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28478289840 (.node 27947359440 (.node 27624717120 (.node 27594871920 (.leaf 27559057680) .empty) (.leaf 27935107200)) (.node 28142033920 (.leaf 28101387600) (.leaf 28226097900))) (.node 29331862560 (.node 28736948240 (.leaf 28500460560) (.leaf 28943874960)) (.node 29427718320 (.leaf 29393123760) (.leaf 29531399040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27547119600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30728617920 (.node 30002852880 (.node 29811141360 (.node 29681051400 (.leaf 29619429840) .empty) (.leaf 29926776880)) (.node 30340630320 (.leaf 30185435280) (.leaf 30562337520))) (.node 31039008000 (.node 30997224720 (.leaf 30961410480) (.leaf 31033038960)) (.node 31116605520 (.leaf 31068853200) (.leaf 31300017840))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32315839920 (.node 31977232560 (.node 31792812480 (.node 31737385680 (.leaf 31638625200) .empty) (.leaf 31892580720)) (.node 32125373280 (.leaf 31992348960) (.leaf 32151239120))) (.node 32998345380 (.node 32654447280 (.leaf 32358165840) (.leaf 32746153440)) (.node 33056543520 (.leaf 33023287440) (.leaf 33134141040))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31543391880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29564655120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25529584080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17208742320 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 34471206000 (.node 33935982080 (.node 33599726160 (.node 33522128640 (.leaf 33341067760) .empty) (.leaf 33754921200)) (.node 34253762400 (.leaf 34104110040) (.leaf 34453298880))) (.node 35151676560 (.node 34542834480 (.node 34530896400 (.leaf 34507020240) .empty) (.leaf 35053658640)) (.node 35559063540 (.leaf 35484237360) (.leaf 35643127520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36755358640 (.node 36515175840 (.node 36315639360 (.node 36160444320 (.leaf 35850054240) .empty) (.leaf 36499422960)) (.node 36664828200 (.leaf 36548431920) (.leaf 36714712320))) (.node 37546114320 (.node 37246809600 (.leaf 37014017040) (.leaf 37370052720)) (.node 37606579920 (.leaf 37561764240) (.leaf 37753475760))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35720725040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 38961009360 (.node 38540101600 (.node 38022784800 (.node 37981001520 (.leaf 37945187280) .empty) (.leaf 38283794640)) (.node 38643564960 (.leaf 38622402000) (.leaf 38876357520))) (.node 39225546360 (.node 39135015920 (.leaf 38976125760) (.leaf 39175662240)) (.node 39729930240 (.leaf 39341942640) (.leaf 40007064240))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41437075680 (.node 40738698000 (.node 40406137200 (.node 40331311020 (.leaf 40324844560) .empty) (.leaf 40583502960)) (.node 41383354320 (.leaf 41359478160) (.leaf 41419168560))) (.node 41786264520 (.node 41514673200 (.leaf 41454982800) (.leaf 41636612160)) (.node 42159957840 (.leaf 42135453360) (.leaf 42290648400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40040320320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37770592860 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43739135440 (.node 43532208720 (.node 42867087120 (.node 42833831040 (.leaf 42549306800) .empty) (.leaf 43144221120)) (.node 43605722160 (.leaf 43574534640) (.leaf 43648605000))) (.node 44230586400 (.node 43913142000 (.leaf 43898025600) (.leaf 43997793840)) (.node 44590356720 (.leaf 44251749360) (.leaf 44851366560))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45695810160 (.node 45328037040 (.node 45103558500 (.node 44928964080 (.leaf 44893149840) .empty) (.leaf 45312387120)) (.node 45549744240 (.leaf 45504098640) (.leaf 45627341760))) (.node 46159439040 (.node 45887521680 (.leaf 45704939280) (.leaf 46041195200)) (.node 46325719440 (.leaf 46209323160) (.leaf 46358975520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44857335600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 48265657440 (.node 47389914000 (.node 47024097120 (.node 46946499600 (.leaf 46791304560) .empty) (.leaf 47153426320)) (.node 47788986960 (.leaf 47722474800) (.leaf 47955267360))) (.node 48420852480 (.node 48343254960 (.leaf 48331316880) (.leaf 48367131120)) (.node 48770041320 (.leaf 48620388960) (.leaf 48819925440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 50127997920 (.node 49740010320 (.node 49352022720 (.node 49266257040 (.leaf 49119230160) .empty) (.leaf 49533083600)) (.node 49875805980 (.leaf 49850863920) (.leaf 49881096720))) (.node 50558311440 (.node 50249936880 (.leaf 50219704080) (.leaf 50515985520)) (.node 50712021360 (.leaf 50645314720) (.leaf 50722912240))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 48938169280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46558512000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42468014160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 51769483920 (.node 51235526160 (.node 51081338880 (.node 50981570640 (.leaf 50896918800) .empty) (.leaf 51136765680)) (.node 51330759480 (.leaf 51280875360) (.leaf 51757545840))) (.node 52145533440 (.node 51841112400 (.node 51835143360 (.leaf 51805298160) .empty) (.leaf 51912740880)) (.node 52436524140 (.leaf 52311813840) (.leaf 52533521040))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 107245741680 (.node 107162175120 (.node 53446433040 (.node 53254721520 (.leaf 52947374480) .empty) (.leaf 53542288800)) (.node 107209927440 (.leaf 107174113200) (.leaf 107239772640))) (.node 107716443120 (.node 107550162720 (.leaf 107317370160) (.leaf 107562414960)) (.node 108093345360 (.leaf 107841153420) (.leaf 108115516080))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52688716080 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 109541832400 (.node 109146454560 (.node 108946918080 (.node 108851062320 (.leaf 108558930480) .empty) (.leaf 109042773840)) (.node 109296106920 (.leaf 109234485360) (.leaf 109426196880))) (.node 110343673440 (.node 109955685840 (.leaf 109800490800) (.leaf 110177393040)) (.node 110648094480 (.leaf 110576466000) (.leaf 110654063520))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 111766294640 (.node 111407868000 (.node 111253680720 (.node 111158447400 (.leaf 110731661040) .empty) (.leaf 111352441200)) (.node 111592288080 (.leaf 111507636240) (.leaf 111740428800))) (.node 112361208960 (.node 111973221360 (.leaf 111930895440) (.leaf 112269502800)) (.node 112613400900 (.leaf 112608110160) (.leaf 112638342960))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 110683908720 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 108352003760 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 113868817920 (.node 113369976720 (.node 113214781680 (.node 113137184160 (.leaf 112956123280) .empty) (.leaf 113222949840)) (.node 113669281440 (.leaf 113551037600) (.leaf 113719165560))) (.node 114145951920 (.node 114086261520 (.leaf 114068354400) (.leaf 114122075760)) (.node 114301146960 (.leaf 114157890000) (.leaf 114533939520))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 116130231360 (.node 115465109760 (.node 115099292880 (.node 114766732080 (.leaf 114700219920) .empty) (.leaf 115335780560)) (.node 115775499840 (.leaf 115542707280) (.leaf 115930694880))) (.node 116370414160 (.node 116279883720 (.leaf 116163487440) (.leaf 116329767840)) (.node 116629072560 (.leaf 116448011680) (.leaf 116793396720))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 114668714160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 117631871280 (.node 117368531280 (.node 117176819760 (.node 117161169840 (.leaf 116985108240) .empty) (.leaf 117221635440)) (.node 117560242800 (.leaf 117385648380) (.leaf 117596057040))) (.node 118237457520 (.node 117898850160 (.leaf 117637840320) (.leaf 118155157120)) (.node 118491413040 (.leaf 118258620480) (.leaf 118576064880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 119946366540 (.node 119344985760 (.node 118840601880 (.node 118790717760 (.leaf 118750071440) .empty) (.leaf 118956998160)) (.node 119655375840 (.leaf 119622119760) (.leaf 119939900080))) (.node 120353753520 (.node 120198558480 (.leaf 120021192720) (.leaf 120329249040)) (.node 121034224080 (.leaf 120974533680) (.leaf 121052131200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 118591181280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 116861865120 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 112749196560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 50748778080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33289336080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 58 119 31349398080) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (119 * (maximumGapScale / 10) : ℕ) 6828581760 =
      [0, 232792560, 10475665200, 10553262720, 10553262720, 41902660800, 62698796160, 69527377920, 80003043120, 82874151360, 83417334000, 83417334000, 90013123200, 90245915760, 100488788400, 114145951920, 114533939520, 124156032000, 125009604720, 131217406320, 131915784000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 119 6828581760 = 31349398080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 58 119 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 58 119 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 58 119 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 58 119 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 58 119 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 58 119 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 58 119 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 58 119 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 58 119 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 58 119 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 58 119 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 58 119 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 58 119 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 58 119 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 58 119 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 58 119 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 58 119 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 58 119 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 58 119 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 58 119 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 58 119 20 phases = true := by
  decide +kernel

theorem exactSample_58_119 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((119 : ℕ) : ℝ)/10) =
      ((31349398080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 58 119 (by decide) 31349398080 6828581760 phases ?_ phasesBound witnessGap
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
