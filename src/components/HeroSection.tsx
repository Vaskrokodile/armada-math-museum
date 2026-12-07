import { motion } from "motion/react";
import { ArrowRight } from "@phosphor-icons/react";
import type { Exhibit } from "../types/exhibit";

interface HeroSectionProps {
  spotlightExhibits: Exhibit[];
  onExploreCollection: () => void;
  onFilterMerged: () => void;
  onOpenExhibit: (slug: string) => void;
}

const FRAME_ASPECTS = [
  "aspect-[4/4]",
  "aspect-[3/4.6]",
  "aspect-[4/4.3]",
  "aspect-[4/2.75]",
  "aspect-[4/3.15]",
  "aspect-[4/4.25]",
];

export function HeroSection({
  spotlightExhibits,
  onExploreCollection,
  onFilterMerged,
  onOpenExhibit,
}: HeroSectionProps) {
  return (
    <section className="bg-white">
      <div className="mx-auto max-w-[1400px] px-6 sm:px-10 pt-8 sm:pt-12 pb-12">
        {/* Atelier Meridian upper row: left rectangular archive tag + right giant Neo-Grotesk title */}
        <motion.div
          initial={{ opacity: 0, y: 10 }}
          animate={{ opacity: 1, y: 0 }}
          transition={{ duration: 0.4, ease: "easeOut" }}
          className="grid grid-cols-1 lg:grid-cols-12 items-end gap-4 pb-4"
        >
          <div className="lg:col-span-6">
            <span className="inline-block border border-[#111111]/45 px-2.5 py-0.5 text-[11px] font-medium text-[#111111]">
              Archive 2026
            </span>
          </div>
          <div className="lg:col-span-6">
            <h1 className="text-5xl sm:text-6xl lg:text-[72px] font-normal tracking-[-0.035em] leading-[1.0] text-[#111111]">
              Armada Museum
            </h1>
          </div>
        </motion.div>

        {/* Full-width 1px architectural divider rule */}
        <div className="border-t border-[#111111]" />

        {/* Lower row: left bold thesis, right concise curatorial prose + rectangular CTA */}
        <div className="grid grid-cols-1 lg:grid-cols-12 gap-6 pt-6 pb-10">
          <div className="lg:col-span-4">
            <p className="text-[15px] font-medium leading-snug text-[#111111] max-w-[28ch]">
              More than a theorem archive — an exhibition of machine-verified mathematics.
            </p>
          </div>

          <div className="lg:col-start-7 lg:col-span-5">
            <p className="text-[13.5px] leading-relaxed text-[#525252] max-w-[48ch]">
              Presenting 126 formally proved conjectures, reductions, and constructions in Lean 4 without sorry, each paired with an interactive 3D geometric plate.
            </p>
            <div className="mt-5 flex flex-wrap items-center gap-5">
              <button
                type="button"
                onClick={onExploreCollection}
                className="inline-flex items-center gap-2 bg-[#111111] px-4 py-2 text-xs font-medium text-white hover:bg-[#D9381E] active:scale-[0.98] transition-colors whitespace-nowrap"
              >
                <span>Explore Collection</span>
              </button>
              <button
                type="button"
                onClick={onFilterMerged}
                className="inline-flex items-center gap-1.5 text-xs font-medium text-[#111111] underline underline-offset-4 decoration-[#111111]/30 hover:decoration-[#111111] transition-colors whitespace-nowrap"
              >
                <span>Merged Exhibits (19)</span>
                <ArrowRight size={12} weight="bold" />
              </button>
            </div>
          </div>
        </div>

        {/* Atelier Meridian signature 6-column staggered-aspect-ratio museum wall strip */}
        <div className="grid grid-cols-2 sm:grid-cols-3 lg:grid-cols-6 gap-4 items-start">
          {spotlightExhibits.slice(0, 6).map((ex, idx) => (
            <button
              key={ex.id}
              type="button"
              onClick={() => onOpenExhibit(ex.slug)}
              className="group text-left focus:outline-none"
            >
              <div className={`w-full overflow-hidden bg-[#F3F3F1] p-2 flex items-center justify-center ${FRAME_ASPECTS[idx] || "aspect-[4/4]"}`}>
                <img
                  src={ex.imagePath}
                  alt={ex.title}
                  className="max-h-full max-w-full object-contain transition-transform duration-500 group-hover:scale-[1.04]"
                />
              </div>
              <div className="mt-2 flex items-baseline justify-between gap-2 text-[11px] text-[#525252] group-hover:text-[#111111] transition-colors">
                <span className="truncate font-medium">{ex.title.split("(")[0].trim()}</span>
                <span className="font-mono shrink-0">{ex.catalogNumber}</span>
              </div>
            </button>
          ))}
        </div>
      </div>
    </section>
  );
}
