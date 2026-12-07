import { useEffect, useRef, useState } from "react";
import * as THREE from "three";
import { OrbitControls } from "three/addons/controls/OrbitControls.js";
import { RoomEnvironment } from "three/addons/environments/RoomEnvironment.js";
import { ArrowsOutSimple, Cube, Pause, Play } from "@phosphor-icons/react";
import type { Exhibit } from "../types/exhibit";
import { buildSculpture } from "./sculptures";

interface MuseumCanvasProps {
  exhibit: Exhibit;
  className?: string;
  interactive?: boolean;
  snapshotMode?: boolean;
  onSnapshotReady?: (finish: (target: Exhibit) => Promise<void>) => void;
}

function disposeGroup(group: THREE.Object3D): void {
  group.traverse((obj) => {
    if (obj instanceof THREE.Mesh || obj instanceof THREE.LineSegments) {
      obj.geometry.dispose();
      const mats = Array.isArray(obj.material) ? obj.material : [obj.material];
      for (const m of mats) {
        m.dispose();
      }
    }
  });
}

export function MuseumCanvas({
  exhibit,
  className = "",
  interactive = true,
  snapshotMode = false,
  onSnapshotReady,
}: MuseumCanvasProps) {
  const hostRef = useRef<HTMLDivElement>(null);
  const [autoRotate, setAutoRotate] = useState(true);
  const [wireframe, setWireframe] = useState(false);

  const autoRotateRef = useRef(autoRotate);
  autoRotateRef.current = autoRotate;
  const resetCamRef = useRef<(() => void) | null>(null);
  const exhibitRef = useRef(exhibit);
  exhibitRef.current = exhibit;

  useEffect(() => {
    const container = hostRef.current;
    if (!container) return;

    const width = Math.max(container.clientWidth, 320);
    const height = Math.max(container.clientHeight, 260);

    const renderer = new THREE.WebGLRenderer({
      antialias: true,
      alpha: false,
      preserveDrawingBuffer: snapshotMode,
      powerPreference: "high-performance",
    });
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setSize(width, height);
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.05;
    renderer.shadowMap.enabled = true;
    renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    container.innerHTML = "";
    container.appendChild(renderer.domElement);

    // Sunlit white-cube gallery studio cyclorama (#F3F3F1)
    const scene = new THREE.Scene();
    scene.background = new THREE.Color(0xf3f3f1);
    scene.fog = new THREE.Fog(0xf3f3f1, 10, 24);
    scene.environmentIntensity = 0.65;

    const pmrem = new THREE.PMREMGenerator(renderer);
    const envTex = pmrem.fromScene(new RoomEnvironment(), 0.04).texture;
    scene.environment = envTex;

    const camera = new THREE.PerspectiveCamera(40, width / height, 0.1, 60);
    const defaultPos = new THREE.Vector3(2.9, 2.05, 3.35);
    const defaultTarget = new THREE.Vector3(0, 0.96, 0);
    camera.position.copy(defaultPos);

    const controls = new OrbitControls(camera, renderer.domElement);
    controls.enableDamping = true;
    controls.dampingFactor = 0.06;
    controls.enablePan = false;
    controls.minDistance = 2.0;
    controls.maxDistance = 7.5;
    controls.maxPolarAngle = Math.PI * 0.52;
    controls.target.copy(defaultTarget);
    controls.update();

    resetCamRef.current = () => {
      camera.position.copy(defaultPos);
      controls.target.copy(defaultTarget);
      controls.update();
    };

    // Architectural skylight & 3-point museum studio lighting
    const hemi = new THREE.HemisphereLight(0xffffff, 0xe2e2dc, 1.2);
    scene.add(hemi);

    const key = new THREE.DirectionalLight(0xfffcf6, 2.25);
    key.position.set(4.8, 7.8, 4.4);
    key.castShadow = true;
    key.shadow.mapSize.set(2048, 2048);
    key.shadow.camera.near = 1;
    key.shadow.camera.far = 20;
    key.shadow.camera.left = -3.2;
    key.shadow.camera.right = 3.2;
    key.shadow.camera.top = 3.2;
    key.shadow.camera.bottom = -3.2;
    key.shadow.bias = -0.0004;
    scene.add(key);

    const fill = new THREE.DirectionalLight(0xe8eef6, 0.75);
    fill.position.set(-4.6, 3.6, -3.2);
    scene.add(fill);

    // Seamless shadow-receiving floor over cyclorama backdrop
    const shadowFloor = new THREE.Mesh(
      new THREE.PlaneGeometry(20, 20),
      new THREE.ShadowMaterial({ opacity: 0.16 })
    );
    shadowFloor.rotation.x = -Math.PI / 2;
    shadowFloor.position.y = -0.06;
    shadowFloor.receiveShadow = true;
    scene.add(shadowFloor);

    let activeSculpture = buildSculpture(exhibitRef.current, wireframe);
    scene.add(activeSculpture.group);

    if (snapshotMode && onSnapshotReady) {
      onSnapshotReady(async (target: Exhibit) => {
        scene.remove(activeSculpture.group);
        disposeGroup(activeSculpture.group);
        activeSculpture = buildSculpture(target, false);
        scene.add(activeSculpture.group);
        const yaw = ((target.sculpture.seed % 100) / 100) * 0.8 - 0.4;
        activeSculpture.group.rotation.y = yaw;
        camera.position.copy(defaultPos);
        controls.target.copy(defaultTarget);
        controls.update();
        renderer.render(scene, camera);
        await new Promise<void>((res) => requestAnimationFrame(() => requestAnimationFrame(() => res())));
      });
    }

    const clock = new THREE.Clock();
    renderer.setAnimationLoop(() => {
      const dt = Math.min(clock.getDelta(), 0.05);
      const elapsed = clock.elapsedTime;
      if (!snapshotMode && autoRotateRef.current) {
        activeSculpture.update(elapsed, dt);
      }
      controls.update();
      renderer.render(scene, camera);
    });

    const ro = new ResizeObserver((entries) => {
      for (const entry of entries) {
        const w = Math.max(entry.contentRect.width, 100);
        const h = Math.max(entry.contentRect.height, 100);
        camera.aspect = w / h;
        camera.updateProjectionMatrix();
        renderer.setSize(w, h);
      }
    });
    ro.observe(container);

    return () => {
      ro.disconnect();
      renderer.setAnimationLoop(null);
      controls.dispose();
      disposeGroup(activeSculpture.group);
      disposeGroup(shadowFloor);
      envTex.dispose();
      pmrem.dispose();
      renderer.dispose();
    };
  }, [exhibit.id, wireframe, snapshotMode]);

  return (
    <div className={`relative w-full h-full overflow-hidden bg-[#F3F3F1] ${className}`}>
      <div ref={hostRef} className="w-full h-full cursor-grab active:cursor-grabbing" />
      {interactive && !snapshotMode && (
        <div className="pointer-events-none absolute inset-x-0 bottom-0 flex items-end justify-between gap-4 p-4 sm:p-5">
          <p className="hidden sm:block max-w-md bg-white/85 backdrop-blur-sm px-3 py-1.5 text-xs text-[#525252] border border-[#111111]/10">
            {exhibit.sculpture.caption}
          </p>
          <div className="pointer-events-auto flex items-center gap-1.5 ml-auto">
            <button
              type="button"
              onClick={() => setAutoRotate((v) => !v)}
              aria-label={autoRotate ? "Pause sculpture rotation" : "Resume sculpture rotation"}
              className="inline-flex items-center gap-1.5 border border-[#111111]/15 bg-white/90 px-3 py-1.5 text-xs font-medium text-[#111111] backdrop-blur-sm hover:border-[#111111] transition-colors"
            >
              {autoRotate ? <Pause size={13} weight="bold" /> : <Play size={13} weight="bold" />}
              <span>{autoRotate ? "Pause" : "Orbit"}</span>
            </button>
            <button
              type="button"
              onClick={() => setWireframe((v) => !v)}
              aria-label="Toggle wireframe geometry"
              className={`inline-flex items-center gap-1.5 border px-3 py-1.5 text-xs font-medium backdrop-blur-sm transition-colors ${
                wireframe
                  ? "border-[#111111] bg-[#111111] text-white"
                  : "border-[#111111]/15 bg-white/90 text-[#111111] hover:border-[#111111]"
              }`}
            >
              <Cube size={13} weight="bold" />
              <span>Mesh</span>
            </button>
            <button
              type="button"
              onClick={() => resetCamRef.current?.()}
              aria-label="Reset camera view"
              className="inline-flex items-center gap-1.5 border border-[#111111]/15 bg-white/90 px-3 py-1.5 text-xs font-medium text-[#111111] backdrop-blur-sm hover:border-[#111111] transition-colors"
            >
              <ArrowsOutSimple size={13} weight="bold" />
              <span>Reset</span>
            </button>
          </div>
        </div>
      )}
    </div>
  );
}
